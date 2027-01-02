# Ki — a Lisp for machine authors

Ki is a programming language whose code is written by AI agents and read by people, who set the tasks.
Status: draft v0.1. There is an implementation in Rust (`old/rust/`, see README.md): a content-addressed store,
operations on the tree, and checking of types, effects, linearity and regions; it also checks proofs and
compiles to machine code. There is also `kic`, a compiler for Ki written in Ki, which compiles itself.

## Purpose

Ki is a language for programs that an AI agent writes, checks and changes by itself, and that people can
trust because the checks are strict and local. It stands on its own: it is meant for ordinary programs (a
server, a command-line utility on Linux or another OS) as well as for programs that run on bare metal.

Its main intended use is an **agent operating system**, built as a separate project on top of the language.
In it an AI agent (with a local or a cloud model) lives in the machine and builds its own world in Ki:
it writes functions and types, keeps journals, and changes the world. What the language gives to that end:

- **No OS needed underneath.** Ki compiles to machine code for AArch64, RISC-V and x86-64 without foreign libraries;
  with `mmio-load`/`mmio-store` drivers are written in Ki itself (example 10.3).
- **Code is checked before it runs.** Every definition is checked (types, effects, linearity, regions; proofs
  where wanted) before it enters the program. Memory safety comes from the checker, not from hardware
  protection, so checked code can share one address space.
- **Effects are permissions.** What a function may do (network, disk, devices, memory, errors) is written in
  its `:eff` and checked; a caller grants exactly the effects it has.
- **Everything is described.** Definitions carry `:doc`; the program can be understood from its catalog and
  descriptions, by a person or a model.
- **The program can change itself.** Definitions are addressed by content: replacing a function is a new
  definition and a new binding of the name, and the old one lives as long as something refers to it. The
  compiler is written in Ki and rebuilds itself.

Cross-cutting principles from which all decisions follow:

- **Locality.** To understand or change a function, the function itself and the signatures of what it calls are enough.
- **Determinism.** The same program is always checked the same way: no heuristic search inside the checker.
- **Explicitness.** Everything that happens at run time is written in the tree. The compiler inserts nothing by itself (destructors, conversions, allocations).
- **Smallness.** The normative description (sections 1–8) should fit in about 8 thousand tokens.

---

## 0. Quick reference: writing a program

This section is a digest of the rules you need to write and run a program. Details and
rationale are in sections 1–9.

### Running, and how a program looks

A program is a file of definitions: `defn`, `deftype`, `extern` … at the top level (`(publish (defn …))`, as in the library, says the same). It starts at `main`, which takes no
parameters and returns the exit code (an integer, `bool` or `unit`). `(import NAME …)` takes modules of the library
(`lib/README.md` lists them, each says at its top how to use it): text, files, lists, exact decimals, dates, matrices, statistics, JSON regular expressions, CSV, gzip, digests and signatures are there, so write only
what is not.

~~~lisp
; count.ki: how often each word of a file occurs
(import text strs map file)

(defn main :in () :out (code u64) :body
  (region g
    (let words (strs-words g (file-read g (file-arg g 1))))
    (strs-sort words)
    (let t (text-new g))
    (loop ((i (the u64 0)) (n (the u64 1)))
      (let w (list-get words i))
      (cond ((>= (+ i 1) (list-len words)) (text-add t w) (text-add t " ") (text-add-u64 t n))
            ((text-eq w (list-get words (+ i 1))) (recur (+ i 1) (+ n 1)))
            (else
              (text-add t w) (text-add t " ") (text-add-u64 t n) (text-add t "\n")
              (recur (+ i 1) 1))))
    (text-add t "\n")
    (text-out (text-done g t))
    0))
~~~

~~~sh
kic run count.ki FILE          # compile it and run it; the exit code is main's result
kic x86_64 count.ki count      # an executable for Linux (also arm64, riscv64)
kic check count.ki             # only check: every error, with its place
kic check x86_64-efi count.ki  # the same for another target, for one that has hw-* say
~~~

**Do not check a program in your head.** Write it, run `kic`: it checks types, borrows, regions, effects and parentheses, says the line
and column of each error and what was expected, and takes a moment. A whole program is written once and mended by the reports.

**A signature says only what is needed.** `:eff` may be left out: `kic` finds what the function does (write it where you want
the promise kept: `:eff ()` is "does nothing but compute"). `:rgn` may be left out, and so may the region of a borrow: `(& str)`, `(& (arr u64))`, `(&! bvec)`.
See "Regions in a signature" below.

**Write flat, with few parentheses.** A body — of `:body`, `let`, `loop`, `region`, `borrow`, an arm of `match` or `cond`, `catch`, `when`, `do` —
is several forms done in order; the value of the last is its value, the others must give `unit`. In a body

- `(let x e)` names the value of `e` for the rest of the body: no nesting. (`(let ((x e) (y f)) body…)` and `(let x e body…)` are the forms with a body of their own.)
- `(cond (c a…) (c2 b…) … (else z…))` is the first arm whose condition holds (without `else`: `()` if none does);
  `(when c a…)` is `(if c (do a…) ())`. `(if c a b)` takes exactly three forms
  (but `(if c a (let x e) b…)` may go on as a body after `a`).
- `(f g x)` names the region `g` in which `f` takes memory, for a function that has region parameters: `(text-new g)`,
  `(file-read g "a.txt")` (short for `((rgn f g) x)`).

These are written out as `let`, `do`, `if` and `rgn` before anything else looks at the program; `cond`, `when` and `else` are words of the language.

`(& r str)` and `(& r (arr u8))` are one type: text is bytes that nobody writes. A literal is a string of any region. A new array that is
not written any more is given on as it is where a shared one is asked for (`(& r T)` for a `(&! r T)` that is used up there).

A refused definition stops `kic` with its report (exit code 1). An abort exits with code 3, an error that `main` raises with code 1. A program built by `kic` says on the
error stream where it aborted: `ki: stopped (exit 3) at line N` (the line of the innermost form, as reports count lines;
` of the module NAME` follows when it is in one; ` of a module` where the name is not known, as in code of a library compiled with `lib`), or `ki: out of memory (exit 3) at line N` (memory, or threads that
cannot be made). A function marked `:total true` has no stop of the first kind (see "Defining a function").

**Input and output.** The language knows no operating system: no files, no network, no clock. It has one way out, the instruction of the
processor that calls the system, and three small functions that go with it (`kic` only):

~~~lisp
(extern os-call :in ((n u64) (a u64) (b u64) (c u64) (d u64) (e u64) (f u64)) :out (r u64) :eff (fs)) ; call number n with six numbers
(extern os-place :in ((buf (& (arr u8))) (at u64)) :out (a u64) :eff ())  ; the address of the element at, for os-call
(extern os-start :in () :out (a u64) :eff ())                            ; the address of what the system put there at the start (the arguments)
(extern os-cpu :in () :out (c u64) :eff ())                              ; the processor: 0 AArch64, 1 RISC-V, 2 x86-64
(extern get-u64 :in ((b (& (arr u8))) (p u64)) :out (n u64) :eff ())    ; the number whose 8 bytes lie in b from p on, the low one first (module bytes)
(extern f32-axpby :in ((y (&! (arr f32))) (i u64) (a f32) (x (& (arr f32))) (j u64) (b f32) (n u64)) :out (u unit) :eff ())    ; y = y a + x b over n elements (module mat)
(extern f32-vaxpby :in ((y (&! (arr f32))) (i u64) (a (& (arr f32))) (o u64) (x (& (arr f32))) (j u64) (b f32) (n u64)) :out (u unit) :eff ())    ; y = y a + x b, a an array (module mat)
(extern f32-copy :in ((y (&! (arr f32))) (i u64) (x (& (arr f32))) (j u64) (n u64)) :out (u unit) :eff ())    ; y = x (module mat)
(extern u64-move :in ((a (&! (arr u64))) (to u64) (from u64) (n u64)) :out (u unit) :eff ())    ; a[to + k] = a[from + k], also where the parts overlap (module part)
(extern u64-copy :in ((y (&! (arr u64))) (i u64) (x (& (arr u64))) (j u64) (n u64)) :out (u unit) :eff ())    ; y[i + k] = x[j + k] (module part)
(extern u64-fill :in ((a (&! (arr u64))) (i u64) (v u64) (n u64)) :out (u unit) :eff ())    ; a[i + k] = v (module part)
(extern print-u64 :in ((x u64)) :out (u unit) :eff (io))                ; the number and a newline, to stdout
(extern print-i64 :in ((x i64)) :out (u unit) :eff (io))
(extern print-str :in ((s (& str))) :out (u unit) :eff (io))            ; the string and a newline
~~~

What a call means is known to a library. For Linux it is the module `linux`: `(import linux)` gives `os-open`, `os-read`, `os-write`, `os-close`,
`os-size`, `os-rm`, `os-mkdir`, `os-rmdir`, `os-rename`, `os-stat`, `os-chmod`, `os-touch`, `os-symlink`, `os-cwd`, `os-dents`, `os-seek`, `os-cut`, `os-lock`, `os-clock`, `os-time`, `os-nap`, `os-sock`, `os-serve`, `os-dial`, `os-take`, `os-limit`,
`os-map`, `os-argc`, `os-arg`, `os-exec`, `os-spawn`, `os-run`, `os-launch`, `os-put`, `os-exit`, all of them ordinary functions (`lib/linux.ki`); `file`, `net`, `date` and the others are
built on it. Failure is a result above `i64::MAX`. Those that take an array and `at` and `n` give 2^64 - 1 and make no call if these are not within the array, and so do those that take
a path with no 0 at its end. Another system has a module of its own with the same names. `os-call` is trusted: what the system does with an address is not
checked by `kic`; `ki-check` takes it that any memory but the stack may have changed. What a program takes on trust (`admit`,
`device`) is listed by `kic check prog.ki trust` (docs/trust.md). `kic TARGET prog.ki OUT doubt` builds the program with
the proved checks kept: one that fails says that the prover was wrong (exit 4). `ki-check` (`proof/`) shows every check that
was left out a second time, apart from `kic`, and is itself proved (docs/trust.md).

**Numbers with a point** have these external functions, each one instruction (or none) of the processor,
with no effect; `lib/float.ki` declares them and builds on them `exp`, `log`, `sin`, `cos`, `pow`, `floor`,
`round`, `min`, `max` and the halves `f16` and `bf16` (to and from `f32`):

~~~lisp
(extern f64-bits :in ((x f64)) :out (r u64) :eff ())                    ; the bits of x; bits-f64 back
(extern bits-f64 :in ((u u64)) :out (r f64) :eff ())
(extern f32-bits :in ((x f32)) :out (r u32) :eff ())                    ; and bits-f32 back
(extern bits-f32 :in ((u u32)) :out (r f32) :eff ())
(extern f64-sqrt :in ((x f64)) :out (r f64) :eff ())                    ; and f32-sqrt
(extern f64-fma :in ((a f64) (b f64) (c f64)) :out (r f64) :eff ())     ; a b + c, rounded once; and f32-fma
~~~

Operands are computed from left to right. The bits of a NaN that an operation makes are those the processor gives and differ
between targets (`0/0` is `0xfff8…` on x86-64, `0x7ff8…` on arm64 and riscv64); every other result is the same on all three.

On x86-64 `f64-fma` is `vfmadd213sd`, which needs a processor with FMA3 (from 2013 on).

**For ciphers** there are four external functions on words, each an instruction of the processor, with no effect, and one that says whether it has them;
`lib/aead.ki` declares them and makes AES-GCM of them:

~~~lisp
(extern aes-mid :in ((a u64) (b u64)) :out (r u64) :eff ())     ; a round of AES without its key: the first 8 bytes of what the 16 bytes a, b become; (aes-mid b a) the others
(extern aes-end :in ((a u64) (b u64)) :out (r u64) :eff ())     ; the last round, which has no MixColumns
(extern clmul :in ((a u64) (b u64)) :out (r u64) :eff ())       ; the low 64 bits of the product without carries (of polynomials over GF(2))
(extern clmul-hi :in ((a u64) (b u64)) :out (r u64) :eff ())    ; and the high 64 bits
(extern cpu-aes :in () :out (yes bool) :eff ())                 ; ask it first: on a processor without them a call of the others ends the program
~~~

The first byte of a block is the lowest of its word. On RISC-V `cpu-aes` is `false`, for a program cannot ask its processor there; the four are Zkne and Zbc.

**For numbers longer than 64 bits** there are three, without effect, to be declared where they are used:

~~~lisp
(extern mul-hi :in ((a u64) (b u64)) :out (r u64) :eff ())           ; the high 64 bits of the product; (*% a b) are the low ones
(extern div-wide :in ((h u64) (l u64) (d u64)) :out (q u64) :eff ()) ; h * 2^64 + l divided by d; 18446744073709551615 if h >= d, when the quotient would not fit (so if d is 0)
(extern bit-len :in ((x u64)) :out (n u64) :eff ())                  ; how many bits x has without its leading zeros: 0 for 0, 1 for 1, 64 for 2^63
~~~

The remainder of `div-wide` is `(-% l (*% q d))`. On x86-64 each is an instruction or two; on arm64 and riscv64 `div-wide` is a short piece of code, as is `bit-len` on riscv64.

stdin, stdout and stderr are the descriptors 0, 1 and 2. `examples/echo.ki` is a complete small program. A
connection from `os-take` or `os-dial` is read and written with `os-read` and `os-write`; `lib/net.ki` and `lib/http.ki` wrap
them, and `examples/serve.ki` is a small web server.

### Modules

`(import NAME ...)` at the top of a file takes the modules named: module `NAME` is the file `lib/NAME.ki`,
looked for in the directory of the program and then in each directory above it (the nearest wins), and then as
`NAME.ki` in each directory named by the environment variable `KI_LIB` (parted by `:`, in order), then beside `kic` itself. A module is a
file like any other: `publish` forms, and imports of its own (looked for from the directory of the program too).
Every module is taken once, after the modules it imports, and all of them before the program; then the program is
checked as if their definitions were written above it. A name of a module is of `a-z`, `0-9` and `-`;
definitions in a module are named with the module's name in front (`buf-put` in `buf`), for all names share one
space. The externs a module uses are declared in it; the program may declare them again.
A macro (published or not) is seen in its own module and in those that import it, directly or through other modules; elsewhere its name
means nothing, and may be that of a variable. A call of one from a module that does not import it is `E-NAME-UNBOUND`, and the message names the import to add.

~~~lisp
(import buf fmt)
(publish (defn main :in () :out (code u64) :eff (io) :body …))
~~~

`E-IMPORT-MISSING`: no such file. `E-IMPORT-CYCLE`: modules import each other. `E-IMPORT-SHAPE`: an import that
names nothing, or a name with other characters. An error in a module is reported with its line in the module and,
from `kic`, the field `:module NAME`. `import` is for files (`kic`), not for operations on a store.

**The store.** Definitions can also be kept in a store, by hash, and edited there as trees: `kis` ([docs/kis.md](docs/kis.md), section 8).
Functions and types stand in any order, and may name each other:

~~~lisp
(defn main :in () :out (r u64) :body (run (stmt.many (box (stmt.show (expr.num 5))) (box stmt.end))))
(deftype stmt :body (enum (end) (show expr) (many (own stmt) (own stmt))))
(deftype expr :body (enum (num u64) (block (own stmt))))
(defn run :in ((s stmt)) :out (r u64) :body (match s (stmt.end 0) ((stmt.show e) (value e)) ((stmt.many a b) (+ (run (unbox a)) (run (unbox b))))))
(defn value :in ((e expr)) :out (r u64) :body (match e ((expr.num n) n) ((expr.block b) (run (unbox b)))))
~~~

Only a macro stands before its uses. One name for two definitions is `E-NAME-TWICE`.
A type that holds itself by value, also through others, is `E-TYPE-INFINITE`: put an `own` between.
Functions that call each other have `div`, unless each has `:dec` and at each call among them the `:dec` of the one called
is shown to be less than that of the caller. A store (`kis`) still takes a definition only after those it names.

### Defining a function

~~~lisp
(defn name :in ((x T)…) :out (r T) :body e…)                       ; what most functions need
(defn name :rgn (r…)? :gen ((a val)…)? :in ((x T)…) :out (r T) :eff (effects…)? :slot true? :total true? :pre p? :post q? :dec (m)? :body e)
~~~

The order of the fields is fixed; `:in ()` is written when there are no parameters. `:out` names the result (`r`); it can be mentioned in `:post`.

**Regions in a signature.** A region is where a borrowed value lives; a signature names one only to say that two things are of the same.

| Written | Meaning |
|---|---|
| `:in ((s (& str)) (a (&! (arr u64))))` | borrows of any regions: nothing to name |
| `:in ((s (& str))) :out (r (& str))` | the result is of the region of the only borrow there is (with no borrow in `:in`: a literal, `static`) |
| `:in ((a (& r str)) (b (& str))) :out (x (& r str))` | with several borrows, name the one that the result is from |
| `:in ((n u64)) :out (r (&! g (arr u64)))` | the result is made in a region `g` that the caller gives: `(f g n)` |
| `:in ((l (& (list (& str)))))`, `(&! g (list (& g str)))` | a list of strings, and one in the region `g` whose strings are there too |

The names are not declared anywhere (`:rgn (g r)` may say them, first those that only the result has). A caller writes a region only for one that no parameter tells: `(f g n)`.

`:inline true` (0.89, `kic` only) writes the body of the function in the place of each call, before anything else is compiled: a small function then costs what a macro costs, and stays a function (its types are checked where it stands,
it can be a value). Arguments are computed first, in their order, once each, as in a call; names cannot clash. What the program does is the same, so `:inline true` is never an error, but some calls stay calls: of a function with `:gen`, `:pre`, `:post`
or `:dec`; one that gives a borrow or takes a function; one that comes back to itself through such functions; one with a `region` in it; a call whose argument for a borrow is neither a variable, nor a part of one `(. x f)`, nor a string, or that gives one variable
for two borrows, one of them `&!`; a call where a name of the body that is not its own is a variable. A stop in such a body is reported with the line of the call. Every call takes the size of the body: for functions of a few operations.
`:total true`, or `:total memory`, which promises more (both `kic` only), promises that the function does not stop: called where its `:pre` holds, it returns. Its `:dec`, and those of its loops, must be shown, else `E-TOTAL`. `(/ n 10)` and `(shr n 1)` are known to be less than an `n` above 0 (any number written out from 2 on, a shift from 1 on; `n` with no sign), `(+% i 1)` to be `i + 1` where `i` is below something.
`kic` refuses it (`E-TOTAL`, with the line) if a check is left in its code (an overflow, an index, a division, a cast,
a bound of `dot`, `split` or `slice`) — each must be shown, as in "Proofs" below; if it calls a function that is
not `:total`, or one whose `:pre` is not shown at that call; if it calls through a function value; and if it
declares `div`. What it may still do is run out of memory (`oom` handled or not, memory for struct values, the
stack, threads that cannot be made): that ends the program with `ki: out of memory`, as without `:total`.
`:total memory` promises that this does not happen either: beside the rest, what may run out must be handled, else `E-TOTAL`. Such a function takes
no `(box e)`, has no `split`, calls neither itself nor a function that calls it (so its stack has a bound), and calls only functions with `:total memory`;
memory of a region gives `oom`, which it catches or declares. In a `guard` all of this is allowed, because a guard gives an error for memory
and stack: `(try (guard n mem (f x)) (catch (e u64) …))`. The system must keep its word: Linux gives addresses before it has the
memory, and may kill a program when that ends (not with `vm.overcommit_memory` = 2). A
`match` with an arm for every value is no check. To bound a sum, bound its parts: `(mod x 1000)`,
`(bit-and x 1023)`, `(shr x 32)` and `(/ x 1000)` of an unsigned `x` have bounds of their own; so have `bit-or`, `bit-xor`
and `shl` of parts that have. The result of a call bound by `let` lies where its `:post` says (`(let ((r (f x))) (+ r 1))`,
not `(+ (f x) 1)`). An operand of `or` may rely on those before it being false, one of `and` on their being true:
`(if (or (>= i (len a)) (= (get a i) 0)) 0 1)` needs no check.

### Types

| Type | What it is |
|---|---|
| `u8 u16 u32 u64 i8 i16 i32 i64` | integers; overflow in `+ - *` is an abort |
| `f32 f64` | floating-point numbers |
| `bool`, `unit` | `true`/`false`; `()` is the only value of `unit` |
| `(& r T)`, `(&! r T)` | shared borrow (read only) and unique borrow (read and write) into region `r` |
| `(& r (arr T))` | array; an array is always behind a borrow, `(arr T)` by itself is not a value type |
| `(& r str)` | string (bytes); the literal `"abc"` is `(& static str)`. A bare `str` is not a type |
| `(own T)` | a value on the heap (`box`/`unbox`) |
| `(own (arr T))` | an array on the heap: `(box (new-arr n x))`, `grow!`, `unbox` (`kic` only) |
| `(-> (T…) R (effects…))` | a function as a value |
| your own name | a type from `deftype`; with parameters — `(opt u64)` |

No conversion is made by itself: a `u8` is no `u64` (`(cast u64 (get s i))` for a byte of a string that is counted with), an integer is no `f64`
(`(cast f64 n)`), and a literal of an `f64` has a point or a power of ten: `(* x 2.0)`, `(the f64 1e21)`, not `(* x 2)`. `(= c 65)` with `c : u8` is right: a literal takes the type of the other side.

### Number literals

A number without an annotation takes its type from the place where it stands: `(+ x 1)`, an `if` branch
when `:out` is known, a function argument, the other branch of an `if` when that one is of an integer type:
`(let ((y (if c 0 x))) …)` with `x : u64` makes `0` a `u64`.
In `let` and in the initial value of `loop` the number takes the type its variable is used as: that of the other operand, of the parameter it is
given to, of the result, of the value `recur` gives the variable. `(loop ((i 0) (s 0.0)) (if (>= i (len a)) s (recur (+ i 1) (+ s (get a i)))))` needs no
annotation. It may be told through other variables (`(let x 3) (let y (+ x 1)) (f y)`), from inside a closure, and for an `if` or a `match` that gives a number in every case.
The uses must agree; in a function with type parameters, in all its copies. There is no type by default: a variable that meets only numbers written out
(`(loop ((k 0)) … (< k 3) … (recur (+ k 1)))`), or only a `cast`, needs its type: `(k (the u64 0))`. Otherwise `E-TYPE-LITERAL`.
An integer is digits, with `-` before them or without, or `0x` and digits to the base 16 in either case: `0xf9030000`, `-0x10`. That is the same
number as the decimal one, everywhere a number may stand; `kis` keeps and shows it as decimal. `1_000`, `1e3`, `0x` are unknown names (`E-NAME-UNBOUND`), and
a number that does not fit its type, or is 2^64 or more, is `E-TYPE-LITERAL-RANGE` (in conditions too).
Negative numbers are written as `-4`. There is no unary minus: `(- 0 a)`, not `(- a)`.

### Built-in operations

| Operations | Operands | Note |
|---|---|---|
| `+ - * /` | two numbers of the same type | overflow and division by zero are an abort |
| `mod`, `+% -% *%` | two integers | `+%` and the others are modular (wrapping), with no abort |
| `bit-and bit-or bit-xor shl shr` | two integers | a shift is by the count modulo the width of the type (`(shl x 8)` of a `u8` is `x`); what `shl` moves out is lost, with no abort; `shr` of a signed number keeps the sign |
| `< <= > >=` | two numbers | `bool`, `unit`, strings, structs cannot be compared this way |
| `= !=` | numbers, `bool`, `unit` | not strings or structs |
| `and or` (any number of operands), `not` | `bool` | |
| `(cast T e)` | number → another numeric type | an integer that does not fit an integer type — abort; `cast%` wraps. From a number with a point to an integer both cut toward zero, give the nearest number of the type when it does not fit, and 0 for NaN; there is no abort |

Operations work only on concrete numeric types. On a type parameter (`:gen ((a val))`)
`<`, `+` and the others do not apply (`E-TYPE-MISMATCH` "operator < needs numbers"): there are no type
classes; the needed operation is passed as a function (example below). There are no other built-in functions (`abs`, `min`, `max`…);
you write them yourself.

### Control flow

~~~lisp
(let ((x e1) (y e2)) body…)       ; binding; (let x e) in a body binds x for the rest of it
(do e1 e2 … en)                    ; the values e1…e(n-1) must be of type unit
(if c a b)                         ; the else branch is required
(cond (c a…) … (else z…))          ; and (when c a…)
(loop ((i (the u64 0)) (acc (the u64 0))) :dec ((- n i))
  (if (>= i n) acc (recur (+ i 1) (+ acc i))))
~~~

A loop is `loop` with `recur` in tail position. Without `:dec` (a measure that decreases and is not below zero)
the function has the effect `div` (may not terminate); with `:dec` it has not. A measure is a
list of expressions: `:dec (i)`, `:dec ((- n i))`, `:dec ((- (len s) i))`. It is checked by `prove`: at each `recur` the new
value is less than the previous one and not below zero (on loop exit the measure is not needed). At run time the measure is not
computed: a wrong `:dec` without `prove` goes unnoticed.

A variable never changes: there is no assignment to one. What changes from round to round is a variable of `loop`, given anew by `recur`; what
must change in place is an element of an array (`set-at`) or a field behind a `&!` (`set!`). `recur` is the last thing done in its round, and
stands directly in the loop, not in a `region`, `try` or call inside it.

Names can be shadowed: a loop variable or a pattern variable may have the same name as a parameter or the result.
Two functions of one name in a program are an error in `kic` (`E-NAME-TWICE`, at the second); a function of a library
compiled before (`with LIB`) may be defined anew, and so may a macro, a type or a `defspec` (since 0.86). What the library has
compiled goes on as it was: its functions call the old one, and a type or a `defspec` named in its text is the old one, so a value of the new type is refused
by an old function (`E-TYPE-MISMATCH`). Two `defspec` of one name in a program are `E-NAME-TWICE` too.

### Structs and enums

~~~lisp
(deftype point :body (struct (x i64) (y i64)))
(deftype shape :body (enum (circle u64) (rect u64 u64) (empty)))
(deftype opt :gen ((a val)) :body (enum (none) (some a)))
~~~

- Fields of enum variants are positional, without names: `(rect u64 u64)`, not `(rect (w u64) (h u64))`.
- Construct: `(point 1 2)`, `(shape.circle 5)`, `(shape.rect 2 3)`, `shape.empty` (without parentheses), `(opt.some x)`, `opt.none`.
  If the variant's type is not visible from the place, state it: `(the (opt u64) opt.none)`.
- What `kic` can take is bounded by the memory of the machine, not by the language; its tables are listed in docs/kic.md ("Limits"): 65535 fields, parameters and variables of a `loop`, a value of 16 MiB, a million variables in a function (past them `E-LIMIT`, which says what to do). A type or a function may have as many type parameters.
- A number is a pattern too, also with a minus: `(match x (-1 a) (0 b) (_ c))`; it must fit the type of `x`. With four numbers or more that lie close together, from 0 on,
  it is one jump by a table on x86-64: the way to write the loop of an interpreter.
- Take apart with `match`; it must list all variants (or have `_`):
  `(match s ((shape.circle r) (* 3 (* r r))) ((shape.rect w h) (* w h)) (shape.empty 0))`.
- A **struct field** is read like this: by value — `(match p ((point x y) x))`; through a borrow —
  `(borrow p b (deref (. b x)))`. A field is written through a unique borrow of the variable:
  `(borrow! p b (set! (. b x) 40))`. The form `(. b x)` works only on a borrow; `(. p x)` on a value is
  the error "field access needs a borrow". So with an error caught, `(catch (e bad) (match e ((bad at) at)))`.
- `match` works on a value and through a borrow: with `x : (& _ shape)`, `(match x ((shape.circle r) (deref r)) …)` gives `r : (& _ u64)`,
  read by `deref`; `(match (deref x) …)` gives the parts themselves, if the value can be copied (numbers, structs and enums of them).
- The arms of a `match`, `cond` and `when` are bodies: several forms, `let` among them.

### Arrays and regions

Memory is taken in a region: `(region g …)` opens a region; on exit it is freed as a whole.

~~~lisp
(defn sum :in ((a (& (arr u64)))) :out (s u64)
  :body (loop ((i (the u64 0)) (s (the u64 0)))
          (if (>= i (len a)) s (recur (+ i 1) (+ s (get a i))))))

(defn fill :in ((a (&! (arr u64)))) :out (u unit)
  :body (loop ((i (the u64 0)))
          (if (>= i (len a)) () (do (set-at a i (* i i)) (recur (+ i 1))))))

(defn squares :in ((n u64)) :out (s u64)
  :body (region g
          (let a (new-arr g n (the u64 0)))      ; a : (&! g (arr u64))
          (fill a)                               ; lent for writing
          (sum a)))                              ; lent for reading
~~~

- `get`, `set-at`, `len` work directly on `a` and do not consume it.
- An array is passed as it is: `(fill a)`, `(sum a)`. (`borrow` and `borrow!` say the same at length, and are needed for a value that is no borrow, a struct or an `own`: `(borrow p b (f b))`.) A variable
  `a` of an `&!` type passed itself to an `&!` parameter is lent for the call (an implicit reborrow, as in Rust): `a` is
  usable again after it, also in a loop: `(do (fill a) (fill a))`, `(put a (put a 0 7) 9)`. It is consumed only if the
  result of the call may hold the borrow (its `:out` is a reference or an array in the same region); after that
  `a` is `E-LIN-REUSE`. Passed to an `&` parameter, `a` is lent the same way as a shared borrow, as with
  `(borrow a q (f q))`: `(sum a)`, and `(two a a)` with both parameters `&`. One variable lent twice in one call,
  unless both times to `&` parameters, or lent while it is borrowed, is `E-LIN-BORROWED`.
- An index out of the array's bounds is an abort (unless `prove` has proved that it cannot happen).
- `(at a i)` is a borrow of element `i` of an array of structs or enums where it lies, as `(. b f)` is of a field: `(. (at a i) x)`, `(set! (. (at a i) x) 5)`, `(f (at a i))`.
- An array of structs: `(get a i)` gives a copy of the element (a struct of numbers is copied); it is taken apart with `match`;
  `(set-at a i (point 1 2))` writes.
- Strings: `(len s)`, `(get s i)` (a `u8` byte). A function with a string: `(defn n :in ((s (& str))) …)`; `run` passes
  a literal to it: `(run n "abc")`.
- Memory taken in a region can run out: that is the error `oom`. `region` itself has no effect: what is taken in it is given back at its end, as the stack is (0.79; before it had `heap`). So a function may have work arrays of
  its own, `(try (region h …) (catch (x oom) …))`, and nothing of that is in its type. `new-arr` in a region of the caller has `(alloc g)`.
- A list of the library, `(list T)`, and a table, `(dict K V)`, hold all that can be copied: numbers, strings and other shared borrows, structs and enums of them.
  `(list-new g "")` is an empty list of strings, `(dict-text g (the u64 0))` an empty table from strings to numbers. A collection holds what lives at least as long as it does: strings
  of its own region, of any region opened outside it, and written out. A string of an inner region is copied into its region first: `(text-part g s 0 (len s))`. What must be used exactly once (an `own`) goes into neither: that is
  what `(own-list T)` is for (module `own-list`), a list on the heap; a table of such values is a `dict` from the keys to the places in it.
- **The heap**, for lists and trees: `(box e)` is an `(own T)`, `(unbox x)` gives the value back and frees it. A type that holds itself does so through `own`. A value
  with an `own` in it is used exactly once on every way (`E-LIN-UNUSED`, `E-LIN-REUSE`): given on, put in another, or taken apart by `match`; to look at it, `(borrow x b (f b))`,
  where a part `rest` of type `(own T)` is seen as `(& _ T)`; to throw it away, `(drop x)`, which frees all of it. When an error is raised past it, `kic` frees it by itself.
  Only a value that a function of its own must close (`file`) is not freed so: there it is `E-LIN-ESCAPE`, and `try` closes it.
  A tree in an array, with indexes for pointers, has none of these rules.
- A part of an array, without a copy: `(slice a off n r body)` — `a : (&! g (arr T))`, and while `body` runs, `r : (&! ρ (arr T))`
  is its `n` elements from `off` (`(slice m (* i cols) cols row (row-times row v))`). `off + n` beyond `(len a)` is an abort, as an index
  is. `a` is not usable in `body` (`E-LIN-BORROWED`); `body` cannot raise errors (`E-SLICE-ERR`; catch them in it with `try`)
  and `recur` cannot leave it; `r` cannot get out (`E-RGN-ESCAPE`). Only a unique borrow can be sliced: `kic` writes `n` in the
  8 bytes before element `off` while `body` runs, and puts them back after.
  `a` may be a field of a unique borrow (since 0.83): `(slice (. d buf) 0 n h (mul h (. d w)))`. Then only this field is lent:
  in `body` the other fields of `d` may be used, not `(. d buf)` nor `d` itself (`E-LIN-BORROWED`). So also in `slice-as` and `split`.
- Bytes seen as numbers, without a copy: `(slice-as f32 b off n r body)` — `b : (&! g (arr u8))`, `off` in bytes, and `r : (&! ρ (arr f32))`
  is the `n` numbers that lie there (little-endian, as the machine lays them out; `off` need not be aligned). `T` is an integer or a
  float type (`E-TYPE`: a `bool` could be a byte that is neither). The rest is as for `slice`.
- A part of an array times a number plus a part of another times a number: `(f32-axpby y i a x j b n)` (0.84; `(import mat)`): `y[i + k] = y[i + k] * a + x[j + k] * b` for each `k` below `n`, each product and
  the sum rounded to `f32`: the same numbers as a loop over the elements gives. The parts must lie within the arrays (else a stop). `y` is a unique borrow, so `x` cannot be the same array; two parts of one are had with `split`.
- The same with a factor of its own for each element: `(f32-vaxpby y i a o x j b n)` (0.87): `y[i + k] = y[i + k] * a[o + k] + x[j + k] * b`. `a` and `x` may be one array. And `(f32-copy y i x j n)`: `y[i + k] = x[j + k]`, a part of an array copied.
- Parts of arrays of `u64` at once (0.89, module `part`): `(u64-move a to from n)` moves `n` elements within `a` (all as they were before, however the parts lie: room for an element in the middle, or one taken out),
  `(u64-copy y i x j n)` copies from another array, `(u64-fill a i v n)` writes `v`. The program stops unless the parts lie in the arrays. Some three times as fast as a loop with `set-at`, also for a few elements. For other elements of 8 bytes
  or for bytes: over `(slice-as u64 …)`.
  Both are in `mat`, with the same rules.
- One number out of bytes that others read too: `(get-u64 b p)` (`(import bytes)`): the 8 bytes of `b` from `p` on, the low one first, with one check that they lie in `b` (else a
  stop). `b` is a shared borrow, so the branches of a `par` may read one file of weights so; `p` need not be aligned. A smaller number is a part of it (`shr`, `bit-and`), an `f64` its
  bits (`bits-f64`).
- A file as an array, read as it is needed: `(map-file r fd off n)` is a new `(&! r (arr u8))` holding the `n` bytes of the open file
  `fd` from byte `off` (`mmap`, private: what the program writes to it stays in memory and does not reach the file). If the file is
  shorter, `n` is 0 or it cannot be mapped, the array is empty: look at `(len a)`. Its length counts as memory of the region: up to 16 TiB in all, 128 GiB in a thread of `par` (less when there are more than some hundred at the same time, or the machine has fewer addresses); the file may be longer than the memory of the machine. The effects are `(alloc r)` and `fs`; with
  `slice-as` the bytes are numbers in place (a file of weights). Not with no operating system.
- A sum of products: `(dot a b)` — `a` and `b` borrows of `(arr f32)` (or `(arr f64)`, `(arr i8)`: below) as long as each other (else an abort, as an index out
  of the array is; `prove` asks `(= (len a) (len b))`) — is the `f32` sum of `a[i] b[i]`, added in a fixed order so that every
  implementation gives the same bits, and the machine can do four at a time: with `m` the length less its rest after division
  by 4, lane `k` is the sum, from the first on, of the products for `i < m` with `i mod 4 = k` (each product rounded, then
  added: no fused multiply-add); then `(s0 + s1) + (s2 + s3)`; then the products from `m` on are added one by one.
  A sum written as a loop is not the same number. `dot` is a word of the language (no name for anything else).
  Over `(arr f64)` (both arrays, `kic` only) it is the `f64` sum in eight lanes: `m` is the length less its rest after division by 8,
  lane `k` the sum of the products for `i < m` with `i mod 8 = k`; then `((s0 + s4) + (s2 + s6)) + ((s1 + s5) + (s3 + s7))`; then the
  products from `m` on one by one. It is some ten times quicker than a loop: `lib/mat.ki` rests on it.
  Over `(arr i8)` (both arrays) `(dot a b)` is the `i32` sum of the products, exact, so in any order, however long
  the arrays are; a sum that no `i32` holds is an abort (it takes more than 131071 elements). `(dot a i b j n)` is the same over the `n` elements
  from `a[i]` and from `b[j]` (`i`, `j`, `n` of type `u64`; the lanes of `f32` counted from `a[i]`, as if those `n` were
  arrays of their own); the parts must lie within the arrays (else an abort). It reads shared borrows, so the branches of
  a `par` can each take blocks of one array of weights: `(dot w (* r cols) x 0 cols)`. With nine operands,
  `(dot a i sa si b j sb sj n)`, `a` and `b` are arrays of `i8` in blocks of 32, each block with its scale, an `f32`, in
  `sa` (from `sa[si]`) and in `sb` (from `sb[sj]`), as weights and input quantized as Q8_0 are: from `acc = 0`, for each
  block `k` in order, `acc = acc + (sa[si + k] * sb[sj + k]) * s`, `s` the exact sum of the 32 products of the block (as an
  `f32`: it is below 2^24); the `f32` `acc`. `n` must be a multiple of 32 and the `n` elements and `n / 32` scales lie
  within their arrays (else an abort). When `a` is an array of `u8` it holds the weights of Q4_0, two in a byte: `i` (even)
  and `n` count weights, block `k` is the 16 bytes from `a[i / 2 + 16 k]`, its weight `t` (`t < 16`) the low half of
  byte `t` less 8, its weight `16 + t` the high half less 8; `b` is of `i8` and the rest is as above (the `n / 2` bytes
  must lie within `a`). With eight operands, `(dot f o t b j sb sj n)`, the weights are read as they are in a GGUF file
  (since 0.19): `f` is an array of `u8` (the file itself, from `map-file`, or its bytes in memory), `o` the byte where the
  first block begins (any, not only an even one), and `t` a `u64` (it need not be written out), the number GGUF gives the
  type: 2 Q4_0, a block of 18 bytes: the scale `d` (`f16`, the low byte first), then 16 bytes of halves as above, less 8;
  3 Q4_1, 20 bytes: `d`, a least value `m` (`f16`), then 16 bytes of halves, not less 8; 8 Q8_0, 34 bytes: `d`, then
  32 of `i8`. `b`, `j`, `sb`, `sj` and `n` are as with nine operands. From `acc = 0`, for each block `k` in order,
  `acc = acc + (d * sb[sj + k]) * s`, for Q4_1 `acc = acc + sb[sj + k] * (d * s + m * u)`, `u` the exact sum of the 32
  elements of `b`; each `*` and `+` rounded to `f32`, `d` and `m` made `f32` exactly. Q4_0 and Q8_0 so give the bits that nine
  operands give with the scales unpacked. Another `t`, `n` no multiple of 32, or a block, an element or a scale outside its
  array is an abort. A row of a matrix: `(dot f (+ o (* i row)) t xq 0 xs 0 n)`, `row` its bytes, `n / 32` times 18, 20 or 34.
  Type 10, Q2_K (since 0.80, on x86-64 only: elsewhere it is an abort as any other `t`), has blocks of 84 bytes for 256
  weights, 8 parts of 32: bytes 0-15 one for each 16 weights, its low half their scale `c` and its high half their least value
  `l`; bytes 16-79 the weights `q`, 2 bits each: weight `t` of part `p` is in byte `16 + 32 (p / 4) + t`, from bit
  `2 (p mod 4)`; then `d` and `m`, two `f16`. `n` must be a multiple of 256; `sb` has a scale for each 32 elements of `b`, as
  above. From `acc = 0`, for each part in order, `acc = acc + sb[..] * (d * s + m * u)`, `s` the exact sum of the 32 `c * q * b`,
  `u` that of the 32 `- l * b`. `row` is `n / 256` times 84. Types 12, Q4_K, and 13, Q5_K (since 0.81, on x86-64 only), are
  the same but for the block, of 144 and 176 bytes: `d` and `m` come first; then 12 bytes `z` with a scale `c` and a least
  value `l` of 6 bits for each part of 32: for `p < 4` `c` is the low 6 bits of `z[p]` and `l` those of `z[p + 4]`, for the
  others their low 4 bits are the low and the high half of `z[p + 4]` and their high 2 bits the top bits of `z[p - 4]` and of
  `z[p]`; then, in Q5_K only, 32 bytes `h`; then 128 bytes of halves: weight `t` of part `p` is the low half (`p` even) or the
  high half (`p` odd) of byte `32 (p / 2) + t`, in Q5_K with 16 added if bit `p` of `h[t]` is set. `s` is `c` times the exact
  sum of the 32 `q * b`, `u` is `- l` times the sum of the 32 `b`. Type 14, Q6_K (since 0.82, on x86-64 only), has blocks of
  210 bytes: 128 bytes of halves, 64 bytes `h` with the high 2 bits, 16 scales `c` of `i8`, one for each 16 weights, then `d`:
  with `g = p / 4` and `r = p mod 4`, the low 4 bits of weight `t` of part `p` are the low half (`r < 2`) or the high half of
  byte `64 g + 32 (r mod 2) + t`, its high 2 bits those of `h[32 g + t]` from bit `2 r`, and `q` is this number less 32. There
  is no least value: `acc = acc + sb[..] * (d * s)`, `s` the exact sum of the 32 `c * q * b`. Type 41, weights of one bit (Q1_0;
  since 0.83, on x86-64 only), has blocks of 18 bytes for 128 weights, 4 parts of 32, so `n` is a multiple of 128: `d`, then
  16 bytes of bits, the lowest of a byte first; a bit 1 is the weight 1, a bit 0 the weight -1, and
  `acc = acc + sb[..] * (d * s)`, `s` the exact sum of the 32 `q * b`. Type 42, Q2_0
  (since 0.86, on x86-64 only), has blocks of 18 bytes for 64 weights, 2 parts of 32, so `n` is a multiple of 64: `d`, then 16
  bytes with 2 bits a weight: weight `j` is in byte `j / 4`, from bit `2 (j mod 4)`, less 1 (so -1, 0, 1 or 2; files use the first three); summed as type 41.
  Over `f64`, `i8` and `u8`, with five, eight and nine operands only in `kic` (the Rust
  implementation, frozen at 0.7, has `(dot a b)` over `f32`).
- Two things at the same time: `(par a b)` runs `a` and `b` (each of type `unit`) together, `a` in a thread of its own,
  and is done when both are. They share nothing that either changes: a variable that is a unique borrow (`&!`) or is
  not a value (an owned array, a linear value) is used by one branch only, unless both only lend it shared
  (`E-LIN-REUSE`); a shared borrow (`&`) and numbers are read by both. Results come back through `&!` arrays given to
  them: `(borrow! x xq (borrow! y yq (par (fill xq) (fill yq))))`, or through the two parts of one array (`split`, `slice2`, below).
  A branch takes memory in regions of its own, opened in it or in what it calls (since 0.18, in `kic`); not in a region
  of outside (`(alloc r)`), and it cannot raise errors (`E-PAR`; catch them in it with `try`, `oom` too, or use `par-raise`, see Errors), and `recur`
  cannot leave it; `io` from both comes in no fixed order. A stop (an index out of an array, memory that is not there) in either stops the program. One `par` may hold
  others through calls. The Rust implementation runs
  `a`, then `b` (one of the ways they may run); `kic` keeps its worker threads (Linux `clone`, each with a stack
  of its own, 512 GiB for its regions and the parts `r` of `split`, and 256 GiB for `box`; on RISC-V 128 GiB and 32 GiB; pages given as they are touched): `a` goes to one that is free, which
  waits for the next `par` when it is done (`futex`), so that a `par` costs a few microseconds; with all of them busy
  one more is made and kept, without an end to how many (since 0.86); if the system gives no thread, `a` runs in the thread at hand, then `b`, with the
  same result (so a branch must not wait for the other). Not with no operating system (it stops with 3). In `kic` a `par` written
  inside a branch of another in the same function is beyond its limits (`E-LIMIT`): put it in a function.
- One array in two parts: `(split a k l r body)` — `a : (&! g (arr T))`, and while `body` runs, `l : (&! ρ1 (arr T))` is
  its first `k` elements and `r : (&! ρ2 (arr T))` the rest, each a unique borrow of its own, so that they can go to the
  two branches of a `par`: `(split y h y1 y2 (par (rows w x y1 0) (rows w x y2 h)))`. `k` beyond `(len a)` is an abort.
  `a` is not usable in `body` (`E-LIN-BORROWED`), the parts cannot get out (`E-RGN-ESCAPE`); `body` cannot raise errors
  nor take memory of a region outside it (`E-SPLIT`; a `region` inside it may), and `recur` cannot leave it. In `kic`
  `l` is `a` itself, its length `k` meanwhile, and `r` the rest, put in the memory for arrays (given back when `body`
  ends): its whole pages, when they are 64 KiB or more, are moved there and back (`mremap`), so that only the bytes of
  the two pages at its ends are copied, and a split costs a few microseconds whatever its size; a smaller `r` (or with
  no `mremap`) is a copy, copied back at the end. Only in `kic`.
- Two parts of one array at the same time, never copied: `(slice2 a i n x j m y body)` (0.85) — while `body` runs, `x` is the `n` elements of `a` from `i` on and `y` the `m` from `j` on,
  each a unique borrow of its own, as the parts of `split`: `(slice2 s 0 k x (+ k 2) k y (par (step x) (step y)))`. The length of an array lies in the 8 bytes before its elements, so between the end of `x` and `y`
  at least 8 bytes of `a` must lie that are in neither: 1 element of 8 bytes, 2 of 4, 8 of 1. They are as they were when `body` ends, as are all elements outside the parts. A part beyond `(len a)`, `y` before the end of
  `x`, or less than 8 bytes between them is an abort. Leave that room when you lay out an array that threads share (a row of `n + 2` numbers `f32` for `n`): then it is parted on any system in a few instructions, whatever its size.
  The rules for `body`, `a` and a field for `a` are those of `slice`. More than two parts: a `slice2` of a part.
- A table written out: `(arr-of i8 -127 -104 1 13)` is an array of type `(& static (arr i8))`, kept in the program and never
  changed (no `heap`, no region). Its elements are numbers (or `true`/`false` for `bool`) that fit the type; `f32` and
  `f64` take numbers with a point. A function gives it a name: `(defn grid :in () :out (t (& static (arr i8))) :eff () :body (arr-of i8 …))`.

### Errors

~~~lisp
(deftype bad-input :body (struct (code u64)))
(defn check :in ((a u64)) :out (r u64)            ; its effects: (err bad-input)
  :body (if (= a 0) (raise (bad-input 7)) a))
(defn safe :in ((a u64)) :out (r u64) :eff ()     ; promised, and checked: nothing gets out
  :body (try (check a) (catch (e bad-input) (match e ((bad-input c) c)))))
~~~

An error is a value of a declared type; a function that can raise it (itself or through a call)
has the effect `(err T)`. `try` with `catch` removes the effect. Out-of-memory is the error `oom`.
The error type is any declared type, including an empty struct `(struct)`. `raise` fits in place of a
value of any type (for example, an `if` branch of type `u64`). `(oom)` is the error `oom` as a value (0.85), so that a program can raise it itself: `(raise (oom))`.

An error out of a branch of `par`: `(import par)`, then `(par-raise T a b)` runs `a` and `b` as `(par a b)` does, and both to their end; an error of the type `T` that `a` raised is raised then, or else that of `b`:
`(par-raise oom (fill x) (fill y))`. `T` is a type whose values can be copied. It is a macro of the library: each branch catches its error into a variable of its own.

**A computation that may be stopped.** `(guard steps mem e)` is the value of `e`, a computation that may be wrong, or never end: code just
written, or given by someone else. Where `e` would stop the program, takes too long or too much, all it took is given back and the error of
type `u64` is raised, which `try` catches. The number says why: 1 a stop (an index, an overflow, a division, a cast), 2 the memory (also an `oom` that
`e` does not catch), 3 the steps, 4 the stack.

~~~lisp
(try (guard 1000000 16777216 (score rule data)) (catch (why u64) 0))
~~~

`steps` (`u64`) is how many calls and rounds of loops `e` may make: the same program with the same data ends at the same step on each machine. `mem`
is how many bytes its arrays may take, as many again its cells of `box`, and as many its stack, which has 4 MiB at least. There is nothing to roll back, because `e` changes nothing outside: a variable made outside cannot be
changed, used up, or lent so that it can change (`E-GUARD`), only read; `e` does no `io`, `fs` or devices, raises no error but `oom` (catch them
in it), and takes memory in regions of its own. So its value is all that comes of it. A `guard` may hold others through calls or directly: the inner one gets no more than the outer
one has left. A `par` in it runs its branches one after the other. In a program with a `guard` in its text every function counts its steps, which costs a few instructions for each call and each
round; other programs pay nothing. A library must have a `guard` in it for a program with a `guard` to be compiled against it. Not with no operating system, not with `unit`,
and not directly in a branch of `par` (put it in a function).

**All or nothing, and data that outlives the program** (`kic` only; `lib/live.ki`). A value of a type declared by `deflive` lies in a file and is
worked on there, as in memory, with nothing read or written as a whole:

~~~lisp
(import live)
(deflive tasks (enum (nil) (cons u64 (own (arr u8)) (own tasks))))     ; numbers, bool, unit, own, and types of deflive
(live-put tasks "/data/tasks" tasks.nil)                                ; what lies there from now on
(with-live tasks "/data/tasks" t (do (add t 1 "one") (count t)))        ; t : (&! _ tasks); the value of the body
~~~

If the body raises an error, or the program ends in it, the value is as it was before: nothing is changed in part. Like that of `guard`, the body
changes nothing made outside it (`E-GUARD`), so all it did is gone with it; it may do `io` and `fs`, which are not undone. Its value holds no
`own` (`E-LIVE`) and no borrow of `t`. With a path on `/dev/shm` this is a transaction on data in memory. `live-read` only looks, `live-as` turns a value of an older type into a
new one. One program at a time is in a value. The errors are of the type `kept-bad` (`lib/live.ki` lists them).

### Effects

What a function does besides its result: `div` (may not terminate), `heap` (takes memory that stays: `box`, arrays on the heap),
`(err T)` (raises error `T`), `(alloc r)` (takes memory in the caller's region), `io`, `fs` and others
(section 4). Without `:eff` the compiler finds them, and `kis` shows them. With `:eff` they are a promise: one that is not in it is `E-EFF-UNDECLARED` (all
that are missing are named at once, in every function, those that only call such a function included; `:in` is the function), one
that never happens only the warning `W-EFF-UNUSED`. A loop or a recursion without `:dec` has `div`: nothing need be done about it, unless `:eff` is written.
The type of a function value names its effects exactly, `(-> (a a) bool (div))`; a function without `:eff` given there takes them.

### Generic functions and functions as values

~~~lisp
(defn max2 :gen ((a val)) :in ((gt (-> (a a) bool ())) (x a) (y a)) :out (r a)
  :body (if (gt x y) x y))
(defn gt-u64 :in ((x u64) (y u64)) :out (r bool) :body (> x y))
(defn max-u :in ((x u64) (y u64)) :out (r u64) :body (max2 gt-u64 x y))
~~~

The type parameter is inferred from the arguments. A function value is the name of a top-level function.

### Closures

A function that is given a piece of code says so with a parameter of the type `(fn (T…) R)`; the caller writes `(fn (x…) e)`, and `e` sees all the variables around it (`kic` only).

~~~lisp
(defn count-if :gen ((a val)) :in ((l (& (list a))) (good (fn (a) bool))) :out (n u64)
  :body (loop ((i (the u64 0)) (n (the u64 0)))
    (if (>= i (list-len l)) n (recur (+ i 1) (if (good (list-get l i)) (+ n 1) n)))))

(count-if ages (fn (x) (> x limit)))                       ; limit is a variable here
(list-each words (fn (w) (dict-change d w 0 (fn (n) (+ n 1)))))   ; d is changed; closures may stand in closures
~~~

- The types of `x…` come from the arguments before it and from the function's type; write `(fn ((x T)) e)` where they do not (`kic` says so).
- The body may be several forms done in order, as that of a function.
- `e` may do anything that is allowed where it stands: read variables, change what a `&!` refers to, raise errors. Its effects are those of the call; the type `(fn (T…) R)` names none.
- The name of a top-level function can be given too: `(list-sort l text-less)`.
- To keep a closure, also in a variable, give it a type: see below. A bare one is no value: it can only be an argument of such a parameter; the function that has it calls it,
  gives it on by its name, or uses it in a closure of its own.
- It cannot take from around it a value that must be used exactly once (an `own`): `borrow` it first. A variable lent with `&!` in the same call cannot be used in it.
- A closure may call the function it stands in; it cannot `recur` to a loop outside it.
- `:pre` and `:post` of the function that takes it hold as ever. One that is `:total` takes only closures that are total. What is proved around a closure of the numbers it takes
  and of the lengths of its arrays (`k` is not 0, `i` is less than `(len a)`) is known inside it.

Nothing is made at run time: the function is compiled anew for each closure given to it, with the closure as a function of its own, and what that takes from around it as parameters. So it costs
what the loop written by hand would.

**Closures that are kept.** A type whose body is `(fn (T…) R)` holds closures. `(handler (fn (x) e))` makes a value of it, `(h x)` calls it. The value is an ordinary one: copied, put in a
variable, a struct or a list, given back by a function (`kic` only).

~~~lisp
(deftype handler :rgn (r) :body (fn ((& req)) (& r str)))
(deftype route :rgn (r) :body (struct (path (& r str)) (run (handler r))))

(list-push routes (route "/big" (handler (fn (q) (if (> (deref (. q n)) limit) "big" "small")))))   ; limit is copied into the value
(match (list-get routes i) ((route path run) (run q)))                                              ; or ((. e run) q), if e is a borrow of a route

(deftype op :body (fn (u64) u64))
(defn adder :in ((k u64)) :out (f op) :body (op (fn (x) (+ x k))))
~~~

- What the closure takes from around it is copied into the value when it is made: numbers, structs, shared borrows, other kept closures. Not a `&!` (give it as an argument of the call:
  `(deftype act :rgn (r) :body (fn ((&! (list u64))) unit))`) and not an `own`.
- If it takes a borrow, or allocates in a region from around it, the type needs a region, `:rgn (r)`: the value lives no longer than what it refers to. A borrow that comes with an argument
  cannot be given back.
- It cannot take a value of its own type, which would hold itself: let it take a borrow, `(new g f)`; a borrow of a kept closure is called in the same way.
- The name of a top-level function will do: `(op double)`.
- The type has no `:gen` and names no effects: a call has the effects of all the closures the program makes of that type. A function that is `:total` cannot call one.
- All closures of a type must be known when the program is compiled: such a type cannot be in a library compiled ahead or in the store (`E-COMPILE` says so); in a module it can.

Such a type is an enum, with one variant for each closure of the program, and a call of it a `match`: no pointer to code, nothing allocated.

### Four whole programs

~~~lisp
; prices.ki: a file of lines `name price`: the lines sorted by price, then the mean
(import text strs list file)
(deftype item :body (struct (line u64) (price f64)))

(defn cheaper :in ((a item) (b item)) :out (r bool) :body
  (match a ((item _ x) (match b ((item _ y) (< x y))))))

(defn main :in () :out (code u64) :body
  (region g
    (let lines (strs-split g (file-read g (file-arg g 1)) 10))   ; 10: the newline
    (let items (list-new g (item 0 0.0)))                        ; the value only says the type
    (let sum (loop ((i (the u64 0)) (sum (the f64 0.0)))
      (if (>= i (list-len lines)) sum
        (do
          (let words (strs-words g (list-get lines i)))
          (if (< (list-len words) 2) (recur (+ i 1) sum)         ; an empty line
            (do
              (let price (text-f64 (list-get words 1)))
              (list-push items (item i price))
              (recur (+ i 1) (+ sum price))))))))
    (list-sort items cheaper)
    (let t (text-new g))
    (loop ((i (the u64 0)))
      (when (< i (list-len items))
        (match (list-get items i) ((item line _) (text-add t (list-get lines line))))
        (text-add t "\n")
        (recur (+ i 1))))
    (text-add t "mean ")
    (text-add-f64 t (/ sum (cast f64 (list-len items))) 2)
    (text-add t "\n")
    (text-out (text-done g t))
    0))
~~~

~~~lisp
; rpn.ki: the value of "2 3 + 4 *": a stack in an array, a string taken apart, errors
(import text file)
(deftype wrong :body (enum (word u64) (few) (many)))             ; an error is a value of a declared type

(defn digit? :in ((c u8)) :out (r bool) :body (and (>= c 48) (<= c 57)))

(defn value :in ((s (& str)) (stack (&! (arr u64)))) :out (r u64) :body
  (loop ((p (text-word s 0)) (n (the u64 0)))                    ; p: where a word begins; n: how many are on the stack
    (cond
      ((< p (len s))
        (let e (text-word-end s p))
        (let c (get s p))                                        ; c : u8
        (cond
          ((digit? c)
            (set-at stack n (loop ((i p) (v (the u64 0)))
              (if (>= i e) v (recur (+ i 1) (+ (* v 10) (cast u64 (- (get s i) 48)))))))
            (recur (text-word s e) (+ n 1)))
          ((< n 2) (raise wrong.few))
          (else
            (let a (get stack (- n 2)))
            (let b (get stack (- n 1)))
            (set-at stack (- n 2)
              (cond ((= c 43) (+ a b)) ((= c 42) (* a b)) (else (raise (wrong.word p)))))
            (recur (text-word s e) (- n 1)))))
      ((= n 1) (get stack 0))
      ((= n 0) (raise wrong.few))
      (else (raise wrong.many)))))

(defn main :in () :out (code u64) :body
  (region g
    (let t (text-new g))
    (let stack (new-arr g 100 (the u64 0)))
    (let code (try (do (text-add-u64 t (value (file-arg g 1) stack)) (the u64 0))
      (catch (e wrong)
        (match e
          ((wrong.word p) (text-add t "unknown word at ") (text-add-u64 t p))
          (wrong.few (text-add t "too few numbers"))
          (wrong.many (text-add t "too many numbers")))
        1)))
    (text-add t "\n")
    (text-out (text-done g t))
    code))
~~~

~~~lisp
; heap.ki: a sorted list on the heap, (own T): made by box, taken apart by unbox, each value used exactly once
(extern print-u64 :in ((n u64)) :out (u unit) :eff (io))         ; writes the number and a new line
(deftype chain :body (enum (end) (link u64 (own chain))))

(defn insert :in ((c chain) (x u64)) :out (r chain) :body        ; c is used up, the result is the new list
  (match c
    (chain.end (chain.link x (box chain.end)))
    ((chain.link y rest)
      (if (<= x y) (chain.link x (box (chain.link y rest)))
        (chain.link y (box (insert (unbox rest) x)))))))

(defn total :in ((c (& chain))) :out (n u64) :body               ; c is only looked at: y : (& _ u64), rest : (& _ chain)
  (match c
    (chain.end 0)
    ((chain.link y rest) (+ (deref y) (total rest)))))

; c is used up and its memory given back; (drop c) would do that without the printing, and kic does it when an error is raised past c
(defn show :in ((c chain)) :out (u unit) :body
  (match c
    (chain.end ())
    ((chain.link y rest) (print-u64 y) (show (unbox rest)))))

(defn main :in () :out (code u64) :body
  (let c (insert (insert (insert chain.end 5) 9) 7))
  (print-u64 (borrow c b (total b)))
  (show c)
  0)
~~~

~~~lisp
; merge.ki: two regions: h for what is needed for a while, g for what is given back
(extern print-u64 :in ((n u64)) :out (u unit) :eff (io))         ; writes the number and a new line

; the result is of a region g that no parameter names: the caller gives it, (merge g a b)
(defn merge :in ((a (& (arr u64))) (b (& (arr u64)))) :out (r (&! g (arr u64))) :body
  (let r (new-arr g (+ (len a) (len b)) (the u64 0)))
  (loop ((i (the u64 0)) (j (the u64 0)))
    (cond
      ((and (< i (len a)) (or (>= j (len b)) (<= (get a i) (get b j))))
        (set-at r (+ i j) (get a i)) (recur (+ i 1) j))
      ((< j (len b))
        (set-at r (+ i j) (get b j)) (recur i (+ j 1)))))
  r)

(defn powers :in ((x u64) (n u64)) :out (r (&! g (arr u64))) :body
  (let r (new-arr g n (the u64 1)))
  (loop ((i (the u64 1))) (when (< i n) (set-at r i (* x (get r (- i 1)))) (recur (+ i 1))))
  r)

(defn main :in () :out (code u64) :body
  (region g
    (let m (region h (merge g (powers h 2 6) (powers h 3 4))))    ; m outlives h
    (loop ((i (the u64 0))) (when (< i (len m)) (print-u64 (get m i)) (recur (+ i 1))))
    0))
~~~

### Proofs (optional)

`(prove f)` checks `:pre`/`:post`, the absence of overflows and out-of-bounds array access, and loop termination.
What is not proved gives the warning `W-PROOF-UNPROVED` with the goal (`:goal`) and the known facts (`:known`);
such checks stay in the code and run at run time — this is normal. What `kic` shows of products is at the end of section 6. The solver of the Rust implementation is linear: of a product of two unknowns
it knows only that it is not negative when both are not, and that it grows with a factor (`i n <= m n` for `i <= m`,
`i n + n <= m n` for `i < m`, with `n >= 0`); `(* i i) >= i` and the like are not shown. Nor is what is not in the facts:
that a loop counter does not exceed its bound is told to it by an invariant `:inv`. How to prove — section 6 and example 10.1.

An index of a matrix kept row after row, `(+ (* i n) j)` with `i < m`, `j < n` and `(= (len w) (* m n))` in the facts, is
shown by the Rust implementation, and by `kic` where the function says it in a `:pre`; for code without checks
in any case, keep the start of the row instead, `ro`, add `n` to it for the next row, and check once per row that the row fits,
`(<= (+ ro n) (len a))` (an `if`, or `:pre` of a function for the row): then `(+ ro j)` with `j < n` is shown and the inner
loop has no checks.

---

## 1. Syntax and representation

The whole grammar:

~~~
tree  ::= atom | "(" tree* ")"
atom  ::= int | float | string | symbol | keyword | hashref
keyword ::= ":" symbol          ; field name
hashref ::= "#" base32          ; reference to a definition by hash
~~~

No reader macros, no shorthand for quote, no infix. `;` to the end of the line is a comment
of the text projection; it does not reach the store (permanent explanations go in the `:doc` field).

Text is only a projection. The tree is what is stored and edited. Each form has a fixed **schema**
(the number and roles of its children); a tree that breaks the schema cannot be written to the store.
Definition forms use named fields in a fixed order:

~~~lisp
(defn clamp
  :in   ((x i64) (lo i64) (hi i64))
  :out  (r i64)
  :eff  ()
  :pre  (<= lo hi)
  :post (and (<= lo r) (<= r hi))
  :body (if (< x lo) lo (if (> x hi) hi x)))
~~~

**Forms written out before the check** (`kic` only). In a file, after the macros are expanded and before anything is checked:

| Written | Read as |
|---|---|
| `(let x e)` in a body | `(let ((x e)) …)` around the rest of the body; `()` if nothing follows |
| `(let x e a…)` | `(let ((x e)) a…)` |
| several forms as a body (`:body`, `let`, `loop`, `region`, `borrow`, `borrow!`, `slice`, `slice-as`, `slice2`, `split`, `catch`, an arm of `match`) | `(do …)` of them |
| `(cond (c a…) … (else z…))` | `(if c (do a…) …)`; `()` for a missing `else` |
| `(when c a…)` | `(if c (do a…) ())` |
| `(if c a (let x e) b…)` | `(if c a (let ((x e)) b…))` |
| `(f g x…)`, `g` a region, `f` with region parameters | `((rgn f g) x…)` |
| `(defn …)`, `(deftype …)`, `(extern …)`, `(defspec …)`, `(deflemma …)` at the top level | `(publish …)` of it |

Reports give the places of the text as it was written; hashes, proofs and libraries see the forms of the right column. In the body of a macro they are
read the same way. A variable may be named by a word that the language knows only at the head of a form (`len`, `dot`, `val`), a definition may not.

**Holes.** `(hole)` or `(hole T)` is a legal node. A tree with holes is stored as a draft and is
type-checked (for each hole, the expected type and context are reported), but it is not compiled or published.

### Top-level forms

| Form | Purpose |
|---|---|
| `defn` | executable function |
| `defspec` | logic function: pure, total, erased at compilation |
| `deflemma` | lemma: the body is the proof, `:post` is the statement |
| `defind` | definition by rules (an inductive predicate, `kic` only): what the rules lead to holds, and nothing else (section 6) |
| `deftype` | `struct` or `enum` (algebraic type); or a function type, in which case it is another name for that type |
| `defmacro` | typed tree transformation |
| `extern` | external function/primitive with a declared (trusted) contract |
| `:slot true` | a function whose place another one may take while the program runs (`slot!`, section 9) |

Fields of `defn`: `:doc? :rgn? :gen? :in :out :inline? :eff? :total? :pre? :post? :dec? :body` (`:inline`, which may stand anywhere among them, and `:total`: `kic` only, see section 0).
Without `:eff` (`kic` only) the effects are those that the body has: the definition is kept, hashed and checked by `ki-check` with them written out.
`:rgn` is the region parameters, `:gen` is the type parameters with a universe (`((a val))`), `:dec` is the termination measure.
Fields of `defspec`: `:doc? :gen? :in :out :inv? :pre? :post? :dec? :body` (`:inv`: `kic` only, see below).
Fields of `deftype`: `:doc? :rgn? :gen? :tag? :univ? :body`, where `:body` is `(struct (field T)…)` or
`(enum (constructor T…)…)`, and `:univ` forces the universe (this is how resources are declared).

**Invariants of types** (`kic` only). `:inv true` on a `defspec` of one parameter, of type `T`, says that what it states holds of
every `T` that is given to a function. It is written once, after the type:

~~~lisp
(deftype counter :body (struct (n u64) (a (arr u64))))
(defspec ok-counter :in ((c counter)) :out (r bool) :inv true
  :body (and (= (len (. c a)) 4) (<= (deref (. c n)) 9)))
(defn at4 :rgn (q) :in ((c (& q counter)) (i u64)) :out (r u64) :eff () :total true :pre (< i 4) :body (get (. c a) i))
~~~

Every `defn` after it in the text with a parameter `p` of type `(& r T)` or `(&! r T)` has `(ok-counter p)` in its `:pre`, and for
a `(&! r T)` in its `:post` too, beside what is written there. It means exactly what it would mean written by hand: a call where it
is not shown goes to the copy of the function with all its checks (in a `:total` function it is `E-TOTAL`), and a `:post` that is
not shown gives nothing to the callers (`kic check FILE prove` names it). So nothing is taken on trust, and inside a function the
value may break the invariant as long as it holds again at the end and at each call that is given it. Where it is written out
already it is not added again.

So the stack of an interpreter needs no checks: with `(and (= (len (. v st)) 65536) (<= (deref (. v sp)) 60000))` for the type `vm`, `(get (. v st) (bit-and i 65535))` and `(set-at (. v st) sp x)` with `sp` just read are not checked, in any
function that is given a `(&! vm)`. Of a value just made by `new` nothing is known: where it is made, say it once, `(if (and (= (len (. v st)) 65536) (<= (deref (. v sp)) 60000)) (run v) ...)`, and `run` and all it calls are the copies without checks.

The loops of such a function have the condition too, for the same parameters: `kic` shows that it holds for the first values and at
each `recur`, as an `:inv` of its own beside the one that is written. Where that cannot be shown (the loop breaks it for a while) it
is left out without a word, and what `:inv` says stays in force; the parameter's name bound anew in between also leaves it out. In
the text that `kic … why` writes it is the field `:tinv` of the loop.

Not covered: a parameter of type `T` itself, a value inside another one, a result. The type is compared as written, so `(pair u64)` and `(pair u8)` are
two. In a store only definitions loaded together with the `defspec` (`load`) get it; one published by itself writes it out.
`E-INV`: another value than `true`, or a `defspec` that has not one parameter.

**Which region fits.** A region opened inside another ends before it. So a shared borrow of the outer one may be given wherever a borrow of the inner one is asked for
(`kic` only): the values of a struct, of a list or of a table, the arguments of a call with one region parameter, the branches of an `if` may come from different regions, and what is made of them
belongs to the shortest of these. `static` outlives all, and the regions of the parameters outlive those opened in the function; of two region parameters nothing is known.
What lies behind a unique borrow, or in a value that holds a unique borrow or an `own`, is of exactly the region its type names: a list in `g` of strings of `g` does not take a string of an inner `h`,
and may not itself be taken for a list of strings of `h`.

**Types with region parameters.** `:rgn (r…)` lets the fields name regions: a struct of borrows of a region
other than its own. An application gives the regions first, then the type arguments: `(view q)`, `(pair q u64)`.
A value of such a type holds the borrows it was made of: it must not outlive them (`E-RGN-ESCAPE`), and what a
struct or an enum is made of is taken to be of one region, the shortest. The same holds for an `own`, a struct or a type with type arguments that such
a value is put into. Where two paths meet (`if`, `match`, `try`, `recur`) and where a value is stored (`set!`, `set-at`),
a region that does not fit is `E-TYPE-MISMATCH`; a value that holds no borrow, such as `option.none`, fits any. A field of a
type without region parameters takes only borrows of `static`. A value that holds a borrow cannot be raised.
A field of `(&! r T)` makes the struct or the enum one that is used at most once (universe `aff`). Read through a borrow of the struct, a field keeps the region the type names, which may
outlive the struct:

~~~
(deftype view :rgn (r) :body (struct (a (& r (arr u64))) (k u64)))
(defn arr-of-view :rgn (q s) :in ((v (& s (view q)))) :out (a (& q (arr u64))) :eff () :body (deref (. v a)))
~~~

### Core expressions

| Group | Forms |
|---|---|
| Basics | literal, variable, `#hash`, `(f a…)`, `((rgn f r…) a…)`, `(let ((x e)…) body)`, `(do e…)`, `(if c a b)`, `(match e (pat body)…)`, `(the T e)`, `(cast T e)` |
| Loops | `(loop ((x init)…) :inv? p :dec? (m…) body)`, `(recur e…)`; without `:dec` the loop gets the `div` effect |
| Memory | `(region r body)`, `(device d (u T address) body)`, `(new r e)`, `(new-arr r n e)`, `(arr-of T x…)`, `(map-file r fd off n)`, `(set-at a i e)`, `(at a i)`, `(box e)`, `(unbox e)`, `(drop e)`, `(borrow x b body)`, `(borrow! x b body)`, `(slice a off n b body)`, `(slice-as T a off n b body)`, `(slice2 a i n x j m y body)`, `(split a k l r body)`, `(deref b)`, `(set! b e)`, `(swap! b e)`, `(grow! (. b f) n e)`, `(box (new-arr n e))`, `(grow! a n e)`, `(guard steps mem e)`, `(. b field)`, `(get a i)`, `(len a)` |
| Errors | `(raise e)`, `(try e (catch (x E) h)…)` |
| Proofs | `(assert p)`, `(use lemma a…)`, `(unfold (f a…))`, `(intro ((x T)…) body)`, `(inst fact a…)`, `(witness e…)`, `(obtain ((x T)…) fact body)`, `(admit p)` |
| Meta (only in macros) | `(quote t)`, `(quasi t)`, `(unq e)`, `(unq* e)` |

About 35 forms. There are no others; everything else is library and macros.
A struct is built by calling the type name, `(point 1 2)`; an enum variant is `type.constructor`:
`(option.some x)`, `option.none`. A function's region parameters are inferred from the arguments; if a region
appears only in the result, it is given explicitly: `((rgn fs-read-all r _) fb)`, where `_` means "infer".
The value of a non-last expression in `do` must have type `unit`: a result cannot be silently discarded.
A function value is a reference to a top-level definition. A closure `(fn (x…) e)` is an argument, for a parameter of the type `(fn (T…) R)`, or is made a value of a type declared so (section 0, `kic` only).

---

## 2. Content addressing

- **Definition hash** = BLAKE3-256 of the canonical serialization of the *core* tree (after macro expansion), where local names are replaced by de Bruijn indices, references to other definitions by their hashes, and `:doc` and names are excluded. Renaming changes nothing; the pattern `_`, which binds nothing, is distinct from an erased binding name. The exception is `extern`: its name is part of the hash, because it is the symbol it links against; two `extern`s with the same signature are different definitions.
- Mutually recursive definitions are hashed as a group: each is written with `%g` for those of the group and hashed, which gives their order; then all are written in this order with `%g.I` for the I-th, and `g` is the hash of that. The hash of the I-th is that of the text `#g.I`. So neither names nor the order of the text matter.
- Each definition has two hashes: **sig** (types, effects, contract) and **impl** (sig + body). Code refers to impl; the proofs of callers depend only on sig (except where `unfold` is used).
- **Names** live separately: a namespace is a map `name → hash`, the only mutable structure. Each agent has its own branch; merging branches is the union of the maps. Only one conflict is possible: one name → different hashes, and it is reported as structured data.
- Definitions are immutable and append-only. "Change a function" = write a new one and redirect the name. The old version stays alongside as long as something refers to it.
- **Cache forever.** Type-checking results, proof certificates and machine code are cached by hash. What was checked once is never rechecked; there is no project rebuild.
- **Edit propagation.** `retarget old new`: if sig is the same, dependents get the new versions automatically and their proofs are reused. If sig changed, a list of dependents with new unmet proof obligations is returned.
- Types are structural by hash: two identical declarations are one type. To tell meters from seconds, `deftype` has a `:tag` field, which is part of the hash.

---

## 3. Type system

~~~
T ::= i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64 | f32 | f64 | bool | unit
    | int                      ; mathematical integer, only in logic
    | tree                     ; program tree, only in functions with the expand effect (§7)
    | (arr T)                  ; sequence; in code exists only behind a reference
    | (& r T) | (&! r T)       ; shared / unique borrow in region r
    | (own T)                  ; owning pointer to the heap
    | (-> (T…) T eff)          ; function reference (no environment)
    | (-> (r…) (T…) T eff)     ; same with its own region parameters: each call takes them anew
    | (-> (r…) ((x T)…) (y T) eff :pre P :post Q)   ; same with conditions (either of the two); the region list may be empty
    | (refine (v T) p)         ; refinement type {v:T | p}
    | (Name T…)                ; application of a deftype
    | a                        ; type parameter
~~~

**Universes.** Each type lies in one of three:

| Universe | Usage rule | What goes there |
|---|---|---|
| `val` | copied freely | numbers, `bool`, `&`, structs of `val` |
| `aff` | at most once | `&!` |
| `lin` | **exactly** once | `own`, resources, everything that contains `lin` |

A type parameter is declared with a universe: `:gen ((a lin))`. Polymorphism is parametric and
compiled by monomorphization. There are no type classes: dictionaries of operations are passed as explicit arguments.
In `kic` a type parameter may stand for a shared borrow too, `(& r str)`, `(& r T)`, `(& r (arr T))`: all such borrows a value holds are of one region, the shortest of those they were made with; written in a type they name the same one. There is no
borrow of a borrow: where `(& r a)` or `(own a)` is asked for, `a` is no borrow; a field that is a borrow is read by `(deref (. b f))`.

A function with `(a val)` is refused for a type that must be used exactly once (`E-LIN-UNIVERSE`); with `(a lin)` it takes any type, and each copy made of it is checked for the
type given: a value used twice or not at all there is an error.

**Finite size.** A type cannot contain itself by value: a struct field or the data of an `enum` variant
of type `T` does not hold `T`, neither directly nor through other types and their arguments (`(option T)` holds `T`). A type
names itself only through a pointer: `(own T)`, `(& r T)`, `(&! r T)`, `(arr T)`, a function type. Otherwise `E-TYPE-INFINITE`
with the edit "wrap in `own`". The rule is the same for all types, including those that appear only in
specifications and proofs: there are no logical (inductive) types without a memory layout yet. A list:
`(deftype ilist :body (enum (nil) (cons u64 (own ilist))))`.

**Types without values.** In code (parameters, result, fields, `let`, `the`, function types), forms whose values cannot be built are not types: a reference to a reference (`(& r (& r T))`, `(&! r (& r T))` …: borrow the value itself) `(arr never)`, `own` of `own`, of a reference and of `never` (`(own (own T))`, `(own (& r T))`, `(own never)`: own the value itself) a reference to `own` (`(& r (own T))`: `borrow` of a variable of type `(own T)` already gives `(& r T)`) and bare `str` (parameter, result, field, `let`, `the`, `(own str)`: a string in code is always behind a reference, `(& r str)`; `(arr str)`, a pair {pointer, length} of strings behind references, remains a type): `E-TYPE-NOT-A-TYPE`. In conditions (quantifiers, `defspec` parameters) a type is only considered, and these forms are allowed there.

**Numbers.** Machine integers are refinements of `int`: `u8 = {v:int | 0 ≤ v < 256}`. So specifications
have no conversions: everything there is `int`. In executable code the operands must be of the same type,
and `(+ a b)` creates the proof obligation "the result fits in the type". Wrapping arithmetic is separate
operations `+% -% *%`. `(cast T e)` requires a proof that the value fits; `(cast% T e)` truncates.

**Inference.** Top-level signatures are always written in full. Inside a body, the types of local
variables are inferred bidirectionally; a literal in `let` or `loop` takes the type its variable is used as, and one that nothing tells requires `(the T e)`. Context is the expected type: the result type from `:out` (including through `if`/`match` branches), the parameter type in a call, the type of the second operand.

**What counts as specification.** `:pre`, `:post`, `:inv`, `:dec`, the arguments of `assert`, `admit`, `unfold`, `use` and the bodies of `defspec`/`deflemma` are specification even inside a `defn`: there all integers are the mathematical `int`, `(- a b)` over unsigned values can be negative, and there are no overflow proof obligations.

**Arithmetic in code.** `(len a)` has type `u64`. `/` and `mod` are division truncating toward zero and the remainder with the sign of the dividend; the proof obligation is that the divisor is not zero and, for signed types, not the case `MIN / -1`. For division by a positive constant the solver knows `c·q ≤ a ≤ c·q + c − 1` when `a ≥ 0`; multiplication by a constant is linear.

**Matching.** A pattern is written like a constructor: `(option.some v)`, `option.none`, for a struct `(point a b)`; there are also a name (binds the value), `_`, an integer literal, `true`/`false`. Example: `(match o ((option.some v) v) (option.none d))`. Matching is exhaustive; a non-exhaustive `match` is an error listing the missing constructors. A value whose type argument is not inferred from anything (`option.none` without a hint) cannot be taken apart by `match`: an annotation is needed (E-COMPILE "a type could not be inferred here; add an annotation"), as in a Rust build. The simplest way is to annotate right away: `(the (option u64) option.none)`.

**Matching behind a reference** (`kic` only). `(match e …)` with `e : (& r T)` or `(&! r T)` looks at the value where it lies and
consumes nothing of it: the names in a pattern are references of the same kind to the parts, so `(deref x)` reads a number and,
through `&!`, `(set! x e)` writes it. A part `(own U)` gives a reference to the `U` it holds, `(own (arr U))` the array, a shared
reference itself. So a list is read without taking it apart: `(match l (list.nil 0) ((list.cons x t) (+ (deref x) (sum t))))` with
`l : (& r list)` and `t : (& r list)`. Of a part that is linear `_` may be said here.

---

## 4. Effects

A function type contains a **set of effect labels**. An empty set means the function is pure and total.

| Label | Meaning |
|---|---|
| `(alloc r)` | allocates memory in region `r` |
| `heap` | takes or gives back memory of the heap (`box`, `unbox`, `grow!` of an array there); a region has no effect |
| `(err E)` | may end with an error of type `E` |
| `fs`, `net`, `io`, `clock`, `rand` | the outside world |
| `(mmio d)` | access to the registers of device `d` |
| `dev` | reaches the machine itself: `device` makes a reference to the registers at an address |
| `div` | may not terminate |
| `dyn` | calls of a function with `:slot true` (late binding), `slot!`, `load-fn`; what runs then is known only while the program runs, so it may also not terminate |
| `admit` | relies on something unproven (`admit` or an untrusted `extern`) |
| `expand` | evaluated only during macro expansion: works with trees (`tree`, §7), has no code |

Rules:

1. The effect of an expression is the union of the effects of its subexpressions. The declared `:eff` must cover the actual one; extra labels are a warning with a ready edit.
2. Effect polymorphism is a row variable: `(-> (a) b (e))` and `:eff (e fs)`.
3. Exactly four forms remove a label: `region r` removes `(alloc r)`; `device d` removes `(mmio d)` (and has `dev`); `try … catch (x E)` removes `(err E)`; a termination proof (`:dec`) removes `div`. The measure is not checked through a function value, so: a definition taken as a value in its own body gives `div` (even with `:dec`); a type that mentions itself inside a function type must give that function type `div` (`E-TERM-FN-TYPE`); otherwise a function could call itself through its own argument.
4. There are no user-defined effects with handlers. Dependencies are passed as arguments.
5. `admit` is contagious, like any effect: a function without `admit` in its type is proven transitively down to the `extern` axioms.
6. `(err E)` compiles to returning a tagged result; there is no stack unwinding and no exception tables.

---

## 5. Memory model

There is no garbage collector. Data lives in three places:

1. **Stack** — `val` values and structs by value.
2. **Region (arena).** `(region r body)` creates an arena; `(new r e)` puts a value into it and returns `(&! r T)`; when `body` is left by any path (a value or `raise`), the whole arena is freed. The type of the result of `body` cannot mention `r`. A region has no effect: its memory is given back at its end, as that of the stack is. `new` has the effects `(alloc r)` and `(err oom)`.
3. **Heap.** `(box e)` → `(own T)`, a linear value; `(unbox x)` returns the contents and frees the cell:
   the next `box` of a value of that size takes it, so lists and trees of `(own T)` that are built and taken apart need no more memory than the largest they were at one time. A cell
   freed in a branch of `par` is used again in that branch, one freed in a `guard` in that `guard`.

**Arrays on the heap** (`kic` only). `(box (new-arr n x))`, with no region, → `(own (arr T))`: `n` copies of `x`, whose type
holds no references. It is linear, as every `(own T)`, and lives until `(unbox a)`, which gives `()` and
frees its memory for the arrays made after it. `(borrow a b body)` and `(borrow! a b body)` give `b : (& ρ (arr T))` and
`(&! ρ (arr T))`: `get`, `set-at`, `len` and every function on arrays work on that. `(grow! a n x)` consumes `a` and gives
the array with `n` elements if it had fewer, the new ones `x`. All of these have the effect `heap` alone: running out of
memory is a stop, as with `box`. A program with no operating system has no such arrays.

**Elements that hold an own.** The type `T` of `(own (arr T))` may be an enum or a struct that holds an `own`. Then `x` in `(box (new-arr n x))` and in `grow!` must be
a variant that holds nothing, written out (`opt.none`); `(get a i)`, `(set-at a i e)` and `(unbox a)` are refused, for they would copy or lose a value; an element
is looked at by `(at a i)`, taken and put by `(swap! (at a i) x)`, and `(drop a)` frees all of them and the array. An array in a region cannot hold such values.

**What an own field holds.** With `c : (& r S)` or `(&! r S)` and `f` a field of type `(own T)`, `(. c f)` is a reference of
the same kind to what the field holds, `(& r T)` or `(&! r T)`; for `(own (arr T))` it is the array: `(get (. c f) i)`,
`(set-at (. c f) i e)`, `(len (. c f))`. `(grow! (. c f) n x)` grows such an array in place, with no region: a structure that
lives long can hold arrays that grow and shrink (`kic` only).

**Taking a value out from behind a reference.** `(swap! p e)`, with `p : (&! r T)`, puts `e` there and gives what was there.
It is the way to a linear value behind a reference, which can be neither copied (`deref`) nor lost (`set!`):
`(let ((old (swap! (. s head) list.nil))) …)`. The place may be a field `(. c f)` of type `(own T)`, then the boxes
change places (`kic` only).

**Devices.** `(device d (u T address) body)` binds `u : (&! d T)` in `body` to the registers of a device at
`address` (a `u64`): `T` is a number or a struct of numbers laid out as the registers are, read and written
with `mmio-load` and `mmio-store`, `(. u f)` for a register. `d` is a new region: `(mmio d)` does not leave the
form, the result may not refer to `d` (`E-RGN-ESCAPE`), nothing is allocated in it (`E-RGN-NOT-ARENA`), and `T`
must be a number or a struct of numbers (`E-TYPE-MISMATCH`). The form has the effect `dev`: a function that
names an address is marked, the drivers it calls only need `(mmio d)` for their own parameter `d`.

**Linearity.** A `lin` value must be used exactly once on every execution path:
passed to a function, returned, or taken apart by `match`/`unbox`. There are no implicit destructors — a resource
is closed by an explicit call (`fs-close`). This rule is checked syntactically on the tree, with no data-flow analysis more complex than branches.

**Borrow.** `(borrow x b body)` introduces a fresh region ρ and `b : (& ρ T)`; inside `body`,
`x` cannot be moved. `borrow!` gives `(&! ρ T)`, and `x` is not accessible at all. ρ cannot
leave `body`. There are no lifetimes as a separate concept: a borrow is a reference into a region,
and the scope of a region is lexical.

**Mutable arrays.** `(new-arr r n e)` allocates in the arena an array of `n` copies of `e` and returns
`(&! r (arr T))`; `(set-at a i e)` writes an element; `(get a i)` and `(len a)` also work through `&!`.
A large array (256 KiB or more) of zeros, `u64` or `u8`, takes no memory until it is written: its pages come from the system as they are touched; the zero may be one that is known only when the program runs (0.89).
A write out of bounds is a `bounds` proof obligation, like a read. For proofs, the length of such an array
is constant, and the elements are treated as unknown at every read.

**Struct with arrays.** A struct field can have the type `(arr T)`: this is an array that lives in the same region
as the struct itself. Such a struct is never a value — it is created directly in a region,
`(new r (state mem tys 0))`, where the array fields hold unique borrows of arrays of **the same**
region `r` (these are consumed), and after that it lives only behind a reference: it cannot be copied (`deref`),
replaced as a whole (`set!`) or taken apart by `match`. From `c : (&! q state)` the expression `(. c mem)` gives
`(&! q (arr u64))`, and from a shared borrow — `(& q (arr u64))`; `(get (. c mem) i)`, `(set-at (. c mem) i e)`,
`(len (. c mem))`, `(deref (. c n))`, `(set! (. c n) e)` work with the field in place and do not consume `c`. This way
the state of a program — several tables and counters — is passed as one parameter.
A field may be such a struct itself (since 0.86), so a model holds its tokenizer: `(deftype model :body (struct (n u64) (voc map)))`. It
lies within the outer one and is made in place, its constructor standing right there as the argument:
`(new r (model 1 (map ks 0 vs 0)))`; anywhere else (in an `if` or a `let`, or what a function gives) it is `E-TYPE-UNSIZED`. `(. m voc)` is
a reference to it, given to the functions of `map` as any other; `(. (. m voc) f)` is a field of it.

**Replacing an array field.** `(set! (. c f) a)`, where `c : (&! r S)` and `f` is an array field of `S`, puts the
array `a : (&! r (arr T))` of the same region `r` in the field (`a` is consumed); the old array stays in the region,
unused, until the region ends. A function makes a larger array with `(new-arr r n x)` and `:eff ((alloc r) (err oom))`;
this is how arrays grow (`lib/vec.ki`). Inside `(borrow! c q …)` the region of `q` is the borrow, not `r`: an array of
`r` does not fit (`E-TYPE-MISMATCH`), and a function that allocates in its region cannot be given `q`
(`E-EFF-UNDECLARED`) — pass `c` itself, it is lent to the call. A shared borrow cannot replace a field.

**Growing an array field.** `(grow! (. c f) n x)`, with `c : (&! r S)` and `f` an array field of `S`, gives the array
`n` elements if it has fewer, the new ones `x` (copied, so of a copyable type); with `n` not more than its length
it changes nothing. It allocates in `r`: `:eff` must have `(alloc r)` and `(err oom)`, and inside `(borrow! c q …)`
it cannot be declared (`E-EFF-UNDECLARED`). When the array is the last thing allocated in its region, it grows in
place; else it is copied, and the old array stays in the region until the region ends. A `vec` that grows alone
thus takes no more room than its own array (`lib/vec.ki`).

**Field as a value.** `(. c f)` of a unique borrow, taken as a value (in `let`, as an argument where a
value is asked for), consumes `c`: otherwise one field could be uniquely borrowed twice. Passed to an `&!`
or an `&` parameter, it is lent as `c` itself would be (see Arrays): `(bytes-copy a p e (. m keys) k)` keeps `m`, unless the
result may hold the borrow. Two different fields of one `c` lent to one call do not overlap, and both may be lent:
`(fill (. q a) (. q b))`, also `(. (. q p) x)` with `(. (. q p) y)` (kic; Rust 0.7 refuses them). The same field twice,
or `c` with a field of it, or a field with a field of that field, is `E-LIN-BORROWED` (lent twice). `(borrow! c q (f (. q mem)))` does the same explicitly. The same holds for a chain of fields: `(. (. c p) y)` as a value consumes `c`, and `(set! (if c (. (. q p) y) …) e)`, where the branches take the field as a value, consumes `q`.
What an `own` or `&!` field leads to is found **before** the operands that stand after it are computed. So in `(get (. c mem) i)`, `(set-at (. c mem) i x)`,
`(f (. c mem) y)`, `(set! (. (. c p) x) y)`, `swap!` and `grow!`, `c` is lent while `i`, `x`, `y` are computed: they may read `c`, but not use it uniquely
(`(get (. c mem) (next c))` with `next` taking `(&! cpu)` is `E-LIN-BORROWED`; `next` could free or replace the array). Compute it first: `(let ((i (next c))) (get (. c mem) i))`.
A place that no such field leads to is not affected: `(set! (. c pc) (next c))` is right.

**Reborrow.** `borrow`/`borrow!` of a variable that is itself a borrow gives
a shorter borrow of the same place, not a pointer to a pointer: from `(&! r T)` one gets
`(&! ρ T)` or `(& ρ T)`, from `(& r T)` — only `(& ρ T)`. This is how a unique borrow is passed to
a function without losing it: `(borrow! buf q (put-le q 0 8 x))`; for a variable passed itself to an `&!`
parameter this is done implicitly (see Arrays): `(put-le buf 0 8 x)`. A unique borrow given up on one branch of an
`if` or `match` and only lent on another is gone after them (not `E-LIN-BRANCH`).

**Regions in signatures** may be left out (`kic` only; section 0, "Regions in a signature"): `kic` writes them out before anything else looks at the
program. A borrow without a region in a parameter `p` is of a region `p%` (`p%2` the next); one in the result is of the region of the parameters if they have one only, `static` if they
have none, else `E-RGN-UNKNOWN`. With no `:rgn` the regions that `:in` and `:out` name are its parameters, those that only `:out` names first. Inside bodies regions are inferred. The
"outlives" relation is inferred from the nesting of `region`/`borrow`.

**Errors and linearity.** `raise` (and a call of a function with `err`) cannot cross a live linear
value: it would leak. In `kic` a value that holds only memory of the heap (`own`, and structs and enums of them) is freed there by
the compiler, the variable made last first; `(drop x)` does the same where the program says so. For any other linear value
(a type with `:univ lin`, an extern's resource) it is the error `E-LIN-ESCAPE`; the fix is to consume the value before the call,
or to catch, clean up and rethrow. A value given already as an argument of a call, of which a later argument raises, is freed too. Data in regions is not affected by this, so the path of least
resistance is to keep data in arenas and make only real resources linear.

---

## 6. Specifications and proofs

**Logic.** Propositions are expressions of type `bool` built from pure total functions (`defspec`), plus
`(forall ((x T)…) p)` and `(exists ((x T)…) p)`, allowed only in specifications. In a specification,
a borrow denotes the value it points to.

**Contract** of a function: `:pre` (the caller must prove it), `:post` (the function must prove it,
the caller receives it), refined types of the arguments and the result, `:dec` — a lexicographic tuple of
non-negative `int`, strictly decreasing on every recursive call or `recur`.
A loop carries `:inv` and `:dec`.

**What was.** In `:post`, in `:inv` and in `assert` of a `defn`, `(old t)` is what `t` was when the function was called
(only `kic`): `t` is a number made from the parameters, the fields and the elements they lead to, as `(old (deref (. c n)))`
or `(old (get a i))`; the names in it are the parameters. So a function that writes through `&!` says what it does:

~~~lisp
(defn tick :rgn (q) :in ((c (&! q counter))) :out (r unit) :eff ()
  :pre  (< (deref (. c n)) 100)
  :post (= (deref (. c n)) (+ (old (deref (. c n))) 1))
  :body (set! (. c n) (+ (deref (. c n)) 1)))
~~~

After a call the caller knows it of what it passed, so three calls add three. What `:post` does not speak of may have
changed: say `(= (deref (. c k)) (old (deref (. c k))))` of a field that stays. `old` in `:pre`, in a `defspec` or in a
lemma is `E-PROOF-OLD`; it is no reserved word, and elsewhere may be the name of anything.

**Proof obligations.** The check produces a finite list of goals of the form
`(goal :at <node> :hyps (…) :prop p)`: preconditions of calls, the postcondition, invariants, index
bounds, overflows, decrease of the measure.

**How a goal is closed.** Every goal must follow from the hypotheses in a **decidable fragment**:
linear integer arithmetic, equality with uninterpreted functions, boolean structure,
`if`. An external solver searches for a derivation and produces a **certificate** (resolution + Farkas coefficients);
the kernel checks the certificate and does not search itself. The certificate is put into the store under the hash of the goal.

Everything outside the fragment the author does explicitly — and this is the "proof format":

| Form | Action |
|---|---|
| `(use lemma a…)` | prove the `:pre` of the lemma, add its `:post` to the hypotheses |
| `(unfold (f a…))` | add the equality `f(a…) = body` (one step). `defspec` definitions themselves are never expanded |
| `(assert p)` | prove `p` and add it to the hypotheses (an intermediate step) |
| `(intro ((x T)…) body)` | prove a `forall`: `body` proves the proposition for arbitrary `x` |
| `(inst fact a…)` | apply a known `forall` to concrete values |
| `(witness e…)` | prove an `exists` by giving a witness |
| `(obtain ((x T)…) fact body)` | unpack a known `exists` |
| `(match (D a…) ((D.R x…) proof)…)` | a known `(D a…)` of a `defind` came from one of its rules: a proof for each |
| `(admit p)` | accept without proof (relied on, also to remove checks); effect `admit` |

Case analysis is an ordinary `if`/`match`; induction is a recursive call of a lemma (with `:dec`).
There is no separate tactic language: **a proof is a program without effects**, which is erased at compilation.

Quantifiers are never instantiated automatically, definitions are never unfolded automatically.
The cost is verbosity; the gain is that the check is deterministic and fast, and its failure is always local
and explainable (section 8).

**What is implemented (`old/rust/src/verify.rs`, operation `(prove root)`).** The proof obligation generator walks
the body once, accumulating path hypotheses; a loop is treated as one arbitrary iteration under
`:inv`. Kinds of proof obligations: `overflow`, `bounds`, `div`, `cast` (the same checks that otherwise
stay in the code), `pre`, `post`, `inv-init`, `inv-step`, `dec`, `assert`, `unfold-pre`, `lemma-pre`,
`obtain`. Solver: case analysis on the boolean structure, Fourier–Motzkin elimination with
Farkas coefficients, congruence (equal arguments give equal values) as separate steps of the
certificate. Every certificate found is rechecked at once by an independent short function;
certificates are not put into the store yet — the check is fast and is repeated on every `prove`.

Refinements to the table above, adopted during implementation:

- a fact is added to the hypotheses only if its proof obligation is proved (`assert`, `:post` after
  `:pre`, an invariant); an unproved fact does not "leak" further;
- the `:post` of a called function, the body of a `defspec` and the `:post` of a lemma are available only if that definition
  is itself `verified`; `extern` ones are axioms;
- recursive `defspec` definitions and lemmas must have `:dec`, and the decrease is proved — otherwise
  `unfold`/`use` would give a contradiction;
- `(intro ((x T)…) body)`: the body must end with `(assert p)`; `(forall ((x T)…) p)` is proved;
- `(inst (forall …) a…)`, `(witness (exists …) e…)`, `(obtain ((x T)…) (exists …) body)` — the quantifier
  is given explicitly as the first argument. Two quantifiers are one fact if they match up to
  the names and values of free variables; the names of bound variables must match literally;
- a value behind `&!` (including an array element) is treated as unknown at every read; for the duration of a `borrow` the array is seen as immutable, and facts about its elements live only until the end of that borrow; after `borrow!` the variable is unknown;
- floating-point numbers are opaque: nothing is proved about them (`(= x x)` is not derived).

**Products, quotients, divisibility (`kic` only).** A term with `*` is brought to a polynomial over whole numbers written in one way,
so what follows by opening brackets needs no lemma: `(= (* a b) (* b a))`, `(= (* a (+ b c)) (+ (* a b) (* a c)))`. Beyond that `kic`
finds what follows from the facts in force, their products two by two and squares: `(<= 0 (* a a))`; `(<= (* a c) (* b c))` from
`(<= a b)` and `(<= 0 c)`; `(< (+ (* y w) x) (* w h))` from `(< x w)` and `(< y h)`; that `2 a = 2 b + 1` cannot be. Where `a >= 0`
and `b > 0` are known, `(/ a b)` and `(mod a b)` stand for `q` and `r` with `a = b q + r`, `0 <= r < b`, `0 <= q <= a` (`q < a`, if `a > 0` and `b > 1`); elsewhere
nothing is known of them. In a function whose program speaks of products in its conditions, the results of `*`, `/` and `mod` in the
code are known so too. It does not find everything: a proof by cases is written with `if` (`(if (< b c) () (if (< c b) () ()))` as
the body of a lemma), a longer way with `assert` on the way. In `(witness F t…)`, `(inst F t…)` and `(obtain (…) F body)` the formula
`F` may be a `defspec` applied whose body is that quantifier: `(witness (math-divides d (* d x)) x)`.

**Definitions by rules (`kic` only).** `defind` defines a condition by the rules that lead to it, where a formula or a recursion on a
number would be clumsy: "there is a way from a to b", "the list is in order", "this state can be reached".

~~~lisp
; there is a way from a to b in g, where each place x leads to (get g x)
(publish (defind path :in ((g (arr u64)) (a int) (b int))
  :body ((refl ((g (arr u64)) (a int)) true (path g a a))
         (step ((g (arr u64)) (a int) (b int)) (and (<= 0 b) (< b (len g)) (path g a b)) (path g a (get g b))))))

(publish (deflemma path-trans :in ((g (arr u64)) (a int) (b int) (c int))
  :pre (and (path g a b) (path g b c)) :post (path g a c) :dec ((path g b c))
  :body (match (path g b c)
    ((path.refl h x) ())
    ((path.step h x y) (do (use path-trans g a b y) (use path.step g a y))))))
~~~

- A rule is `(NAME ((x T)…) CONDITION (D t…))`: for all `x…`, where the condition holds (`true`: always), `(D t…)` does. `D` may stand in the
  condition only by itself or as a part of an `and` there, not under `or`, `not` or a quantifier nor in the terms (`E-IND`).
- `(D a…)` is a condition like any other: in `:pre`, `:post`, `:inv`, `assert`, under quantifiers, in a `defspec`.
- A rule is used as a lemma: `(use path.step g a y)` shows the condition and gives the conclusion.
- `(match (D a…) ((D.R x…) proof)…)` in a lemma, with one branch for each rule: `(D a…)` must be known, and in the branch the rule was the last
  one used, so its condition holds and `a…` are the terms of its conclusion; `x…` are names for the variables of the rule. A branch for a rule that
  cannot have been the last contradicts itself, and there `()` is enough: what contradicts itself shows anything in a lemma, `false` as well.
- Induction is a lemma that uses itself: `:dec ((D a…))` is the number of rules on the shortest way to `(D a…)`, which is less for
  each `(D t…)` in the condition of the rule in a `match`.
- The parameters of `D` are numbers or arrays, as many as wanted. It exists in proofs only and costs a program nothing:
  a function carries it in `:inv` and `:post`, with `(use path.step g a x)` at each step of its loop.

`lib/math.ki` holds definitions and proved lemmas to `use`: powers, sums, factorials, divisibility, quotients, the greatest common
divisor. A function that computes it, shown to do so:

~~~lisp
(import math)
(defn gcd :in ((a u64) (b u64)) :out (r u64) :eff () :post (= r (math-gcd a b)) :body
  (loop ((x a) (y b)) :inv (= (math-gcd x y) (math-gcd a b)) :dec (y)
    (do (unfold (math-gcd x y))
      (if (= y 0) x (recur y (mod x y))))))
~~~

Status `verified`: all proof obligations of the definition are proved and it contains no `admit`. This is partial
correctness: if the function returned a result, `:post` holds.

**Trusted base:** the kernel's checking of types/effects/linearity, the proof obligation generator, the certificate
checker, `extern` axioms. Not trusted: the solver, macros, macro expansion, type
inference, the agent. The code generator is trusted (see section 11).

---

## 7. Macros

~~~lisp
(defmacro unless
  :in   ((c (syn expr bool)) (body (syn expr unit)))
  :out  (syn expr unit)
  :body (quasi (if (unq c) () (unq body))))
~~~

- A macro is an ordinary function of the language over the type `tree`, run by the interpreter at compile time. Its effect is `expand`: trees live only during expansion (memory for them is the interpreter's concern). Macros have no input/output, so expansion is deterministic and is cached.
- `syn` schemas: `(syn expr T)`, `(syn type)`, `(syn ident)`, `(syn pat)`, `(syn list S)`, `(syn tuple S…)`. **On input** the arguments are checked against the schema before the macro runs; **on output** the result is checked against the schema and then by the ordinary type check.
- Hygiene: free names in `quasi` are resolved to hashes at the moment the macro is defined; binders that the macro introduces are renamed automatically.
- The hash of a definition is computed from the expanded tree. The source tree with the macro call is stored next to it as a projection; an error in the expanded code is addressed both to the call node and to the expansion node.
- Macros can produce proofs (a proof is also a tree), but this gives them no extra trust: the kernel checks the result.
- **The body is Ki.** The body of `(defmacro name :in ((x (syn kind))…) :out (syn kind) :body e)` is an expression that is computed when a call is
  expanded; its value is a tree that takes the place of the call. It is checked as the body of
  `(defn name :in ((x tree)…) :out (out% tree) :eff (div heap (err oom) expand) :body e)`, before any expansion, and it may use all of the language
  and call any function of the program or of a module: arrays, regions, `box` and owned values, strings, numbers with a point, closures and functions held
  in a value, `raise` and `try`, `grow!`, `split`, `slice2`, `par` (its branches one after the other), generic functions. A value computed then is the one the
  program would compute: the same widths, wrapping and rounding; what stops a program (an index past the end, an overflow, a division by 0) is
  `E-MACRO-EVAL`. The same function works at expansion and in the program:
  ~~~lisp
  (defn fib :in ((n u64)) :out (r u64) :eff (div)
    :body (loop ((i (the u64 0)) (a (the u64 0)) (b (the u64 1))) (if (>= i n) a (recur (+ i 1) b (+ a b)))))
  (defmacro fibc :in ((n (syn expr))) :out (syn expr) :body (quasi (the u64 (unq (fib (num n))))))
  ; (fibc 10) expands to (the u64 55)
  ~~~
  Not computed (`E-MACRO-EVAL`): what needs a system or a device (`os-call`, `device`, `map-file`, `guard`), `dot` over blocks of packed numbers, and
  an `extern` other than the eight of floating point (`f64-bits`, `f64-sqrt`, `f64-fma`…). A literal whose type only its use tells, as an operand of a wrapping, bit
  or floating operation of two literals, needs `(the T …)`.
- **Trees: the type `tree` and the effect `expand`.** A function that declares `expand` can work with program trees, in parameters, results, `let`, `the`.
  Only there, and only if no variable has that name, these words are forms:

  | Form | Value |
  |---|---|
  | `(quasi T)` | a tree from a template. In it `(unq e)` is the value of `e`: a tree, a number of any type, a `bool` or a string; `(unq* e)` the elements of a list, spliced in |
  | `(quote T)` | the tree `T` as written: `unq` in it is not read, no name is made private |
  | `(len t)`, `(at t i)`, `(drop t i)` | how many elements; the `i`-th; the list of those from the `i`-th on |
  | `(is-word t w)`, `(is-name t)`, `(is-list t)`, `(same a b)` | `bool`: is `t` the word `w`, a name, a list; are both the same word |
  | `(num t)`, `(as-str t)`, `(join a b)` | the number written there, a `u64`; the string literal that writes `t`; one word made of two |
  | `(tree-str t)` | a `(& static str)`: what the string literal `t` holds, or the text of `t` |
  | `(str-tree s)` | the tree that the string `s` holds: one form, else `E-MACRO-EVAL` |
  | `(fail)`, `(fail "why")` | no value: the expansion is refused, `E-MACRO-FAIL` with that message |

  With `tree-str` and `str-tree` a macro can read a language of its own from a string:
  ~~~lisp
  (defmacro formula :in ((s (syn expr))) :out (syn expr) :body (str-tree (tree-str s)))
  ; (formula "(+ (the u64 40) 2)") expands to (+ (the u64 40) 2)
  ~~~
  Such a function is checked like any other: types (`=` and arithmetic do not take trees), effects (it cannot be called from ordinary code: `E-EFF-UNDECLARED`),
  the shape of a template (`quasi` or `quote` inside one, `unq` outside of one: `E-SHAPE-UNSUPPORTED`). It has no code. A macro call in a template is data: the next
  pass expands it, so an expansion may hold macro calls.
- **A macro is a function over trees**: from a macro body and from a function with `expand` it is called as one, with as many arguments as parameters
  (a list parameter takes one tree, a list), `E-MACRO-ARGS` otherwise. It may call itself:
  ~~~lisp
  (defmacro rev-acc :in ((xs (syn expr)) (acc (syn expr))) :out (syn expr)
    :body (if (= (len xs) 0) acc (rev-acc (drop xs 1) (quasi ((unq (at xs 0)) (unq* acc))))))
  (defmacro rev :in ((xs (syn list expr))) :out (syn expr) :body (rev-acc xs (quasi ())))
  ; (rev 3 10 -) expands to (- 10 3)
  ~~~
  A macro that an ordinary function calls is expanded there when that function is computed for a macro.
- **A call where definitions stand** may expand to several: `(do (publish …) (publish …) …)` (`publish` is written into the template as
  `(unq (quote publish))`, for it is no word of the language). So a macro makes the functions of a type: `deflive` of `lib/kept.ki`.
- **Schemas.** `(syn expr)` any tree; `(syn expr T)`: an argument put into the expansion as it is becomes `(the T argument)`, and with `:out (syn expr T)` the
  whole expansion becomes `(the T expansion)`, so the ordinary check of the expanded code checks the schema too; a part of an argument (`at`), a tree built anew
  and an argument that does not get into the expansion are not checked. `(syn ident)`: a name, else `E-MACRO-SYN`; `(syn type)`, `(syn pat)` any tree; `(syn list K)`
  the remaining arguments.
- **Hygiene.** Every word of a template that is not a keyword, a word of the language, the name of a definition or a macro is a name the template introduces, and it
  is distinct in each expansion (`x` becomes `x%n`, one `n` for the whole expansion with the calls inside); a field in `(. e f)` is not touched. So a free name of
  a template can only be global, and names of the caller get in through `unq`. To give the caller's code a name: `(quasi (let (((unq (quote it)) (unq c))) (unq b)))` binds
  `it`, visible in `b`.
- **Order and errors.** Field order: `:doc` (optional), `:in`, `:out`, `:body`. A macro stands before its uses (`E-NAME-UNBOUND`); a template may name a later one. Errors
  of a definition: `E-MACRO-SHAPE`, `E-MACRO-NAME` (the name is taken), `E-SHAPE-NAME` (a word of the language), and those of any function; of a call: `E-MACRO-ARGS`,
  `E-MACRO-SYN`, `E-MACRO-EVAL`, `E-MACRO-FAIL`, `E-MACRO-DEPTH` (more than 10000 passes). An error inside an expansion is shown at the call, one in an argument in its own place.
  The name of a local variable that is also the name of a macro seen there (see Modules) is read as a call where it stands first in a list. The limits are in docs/kic.md.

---

## 8. Tree editing and diagnostics

### Node addresses

`(@ <root> <step>…)`, where the root is a name or a hash, and a step is a field key or a child index
(0 is the head of the form). `(@ clamp :body 2)` is the "then" branch of the outer `if`.

### Operations

Modifying (each returns a new root hash and a list of diagnostics):

| Operation | Action |
|---|---|
| `(replace addr tree)` | replace the node |
| `(insert addr i tree)` | insert a child at position `i` |
| `(delete addr)` | delete the node |
| `(wrap addr template)` | wrap: in the template, `_` marks the place of the old node |
| `(unwrap addr i)` | replace the node with its `i`-th child |
| `(move from to i)`, `(swap a b)` | move / swap subtrees |
| `(set-field root :key tree)` | set or replace a field of a definition |
| `(rename addr new)` | rename a binder and all its occurrences (the hash does not change) |
| `(define tree)` | store a new definition, return its hash |
| `(bind name hash)`, `(unbind name)` | change the namespace |
| `(retarget old new)` | redirect dependents (section 2) |
| `(tx :base? h op…)` | an atomic group of edits, and of `(publish tree)`; intermediate states are not checked |

Reading: `(get addr :depth n)`, `(sig root)`, `(check root)`, `(names)`, `(type-of addr)`, `(ctx addr)` (variables in scope
with their types and ownership state), `(goals root)`, `(deps h)`, `(dependents h)`,
`(find pattern)` (search by a tree pattern or by a signature).

Guarantees:

- An operation whose result violates the schema of a form is rejected as a whole. The store never holds syntactically invalid trees.
- A child index counts all list elements in a row, keys included: in `(loop ((i 0)) :inv p :dec (d) body)` the body is child 6. The easiest way to get the exact address of a node is the `:at` of a diagnostic.
- The root of an address is a name or a hash. An edit **by name**, after a successful check, redirects the name to the new version; if the result is a draft (errors or holes), the name stays on the previous version, and the draft is available by its hash. An edit **by hash** does not touch names; to publish the result, use `(bind name #hash)`. A draft cannot be published.
- `:base` is the hash of the version the agent worked from. If the name already points to another hash, the group is not applied and returns both hashes: optimistic locking without lost work.
- In a `tx` functions and what calls them change their signatures together, in any order: a use of one that the group changes is a use of its new version. All of the group checks, or no name changes: what does not check is kept as a draft and reported, and what uses it is not looked at. Definitions outside the group keep the versions they had (`retarget`).
- States of a definition: `draft` (has errors or holes), `checked` (types, effects, linearity, regions), `verified` (plus all proof obligations closed). In the implementation, only the separate operation `(prove root)` gives `verified`; `define`, edits, `check` and `names` show at most `checked`.
- An edit never breaks anything for others: it creates a new definition, and the old one stays alive.

### Diagnostics

The output of a check is a list of `diag`. The format is the same for all errors:

~~~lisp
(diag
  :code     E-PROOF-POST            ; from a closed catalog
  :severity error                   ; error | warning | info
  :at       (@ #9c1fk2 :body 2)     ; the offending node
  :related  ((@ #9c1fk2 :post 2))   ; nodes it conflicts with
  :expected (<= r hi)               ; the violated expectation
  :found    (= r lo)                ; what is actually known
  :hyps     ((< x lo))              ; hypotheses at this point
  :counterexample ((x 0) (lo 5) (hi 3))
  :fixes
  ((fix :effect "strengthen the precondition"
        :ops ((set-field (@ #9c1fk2) :pre (<= lo hi))))
   (fix :effect "weaken the postcondition"
        :ops ((replace (@ #9c1fk2 :post) (or (> lo hi) (and (<= lo r) (<= r hi))))))))
~~~

- `:fixes` are ready edit operations; the agent can apply any of them as is. The fixes are ordered from those that keep the contract to those that change it.
- **What `kic` says of what is not proved** (`kic check FILE prove`: `W-PROOF-UNPROVED`, for a step of a proof and for each check that stays in the program; `E-TOTAL` in a `:total` function): `:in` the function, `:goal` what must hold there, in
  the names of that place, the first part that does not follow; `:part`, when the goal is a `defspec` applied, the part of its body that does not; `:known` what is known there of the variables and lengths in the goal; `:fix` what to write,
  mostly a condition to be copied into `:pre`. There is no `:fixes`, `:missing` or `:counterexample`.
- `:hint` is a string: with an error of parentheses, or a list with too few or too many parts, the place where a `)` is likely missing or one too many, by the indentation of the lines (`kic` only).
  With other errors too, if the lines of the definition show that a `)` stands in the wrong place though their number is right; and where two function types differ only in their
  effects, errors or regions, what the difference is. In a function type of a report `r1`, `r2`… are its own region parameters, in the order of its parameters.
- `:counterexample` is given when the solver has found a model; `:missing` is given when the goal is outside the decidable fragment (with an indication of which fact is missing: `(unfold (count a 0 x))`, `(inst …)`).
- The catalog of codes is closed and versioned together with the language. Groups: `E-SHAPE-*` (form schema), `E-NAME-*`, `E-TYPE-*`, `E-EFF-*`, `E-LIN-*`, `E-RGN-*`, `E-PROOF-*`, `E-TERM-*`, `E-MACRO-*`, `E-IMPORT-*` (modules of a file), `E-STORE-*` (store conflicts).
- An unknown name or a wrong number of arguments: when the first is met, all others of these in the program and its modules are looked for and reported at once (0.89).
- Errors do not cascade. `kic` names one error in the body of a function, then takes that body for one of the right type and goes on with the other functions, so one answer, of `kic check` or of a build, has the first error of each. An error outside
  the bodies (a type, a head, a macro, a parenthesis) ends the list, and so do 15 seconds.

---

## 9. Execution

**Pipeline:** source tree → macro expansion → core → check (types, effects, linearity,
regions, proof obligations) → monomorphization → erasure of logic (`defspec`, lemmas, refinements, proof
forms) → SSA → machine code. Each stage is cached by the hash of the definition.

**Native code and bare metal.** There is no runtime: no collector, no stack unwinding, no
hidden allocations. A function without `heap` in its type leaves nothing behind in memory; what it may
need while it runs is its stack and its regions. The call graph over hashes is acyclic, and recursion is possible only inside
a group. So for non-recursive code the stack depth is computed statically. Targets: x86-64,
AArch64, RV64/RV32.

**Data layout and calling convention (v0, of the Rust implementation; for `kic` see "How a function is called" below).** 64-bit targets, on top of the C convention
of the given platform, so that compiled code is called from C and back without shims.

| Type | Representation |
|---|---|
| `bool`, `u8`…`i64`, `f32`, `f64` | a scalar of its own width |
| `unit`, `oom` | no representation (size 0) |
| `(& r T)`, `(&! r T)`, `(own T)` | a pointer |
| `(& r str)`, `(& r (arr T))` | a pair `{ptr, len: u64}`, 16 bytes |
| `struct` | fields in order, each aligned by its type, size a multiple of the alignment; a field `(arr T)` is a pair `{ptr, len}` |
| `enum` | an `i32` tag at offset 0 (the constructor number in declaration order), then the constructor's fields; the size is that of the largest constructor |

Function parameters, in order: one arena descriptor for each `:rgn` parameter (0 if the region
is not an arena); the `:in` parameters (scalars by value, compound values by address; the callee does not change
the memory at the address; `unit` is not passed); `ret_out`, the address for the result, if the result is compound
or the function can end with an error; `err_out`, the address for the error value, if `:eff` has
`(err T)`. A function without errors returns a scalar in the usual way. A function with errors returns
`i32`: 0 is success, k is the k-th `(err T)` entry of `:eff` in written order. There is no stack unwinding: `raise`
is freeing the active regions and returning the tag; `try` is a jump to a label.

Generic functions are monomorphized on demand. Proof forms and specifications are erased.
`extern f` links to the symbol `ki_f` (hyphens are replaced with `_`). The runtime is five
functions: `ki_region_new/alloc/free`, `ki_alloc/free` (for `box`), `ki_abort`; a program without
`heap` needs only the last one.

**What is not proved is checked at run time.** Overflow of `+ - *`, an index out of bounds,
division by zero, a `cast` out of range are proof obligations (section 6). A proved obligation leaves
no check in the code; an unproved one compiles to a check that calls `ki_abort`. So
`checked` code is memory safe but can abort, while a fully proved function
(example 10.1) contains no checks at all.

Proofs rely on `:pre`, so a function with `:pre` is compiled in two variants:
the trusting one (checks proved from `:pre` are removed), which is called only from places where `:pre` is
proved, and the defensive one (all checks in place), for the other calls, for `run` and for export
to an object file. If the invariant or `:post` of the function is not proved, no checks
are removed at all. What `(admit p)` says is relied on like a proved fact, also to remove checks: that is the way to
say "trust me" in a hot loop (`(admit (<= n (len a)))` before a loop over `i < n`), and the function says so in its type,
with the effect `admit`; it is never `verified`.

A function value is a code address: a definition taken as a value gives the address of a small thunk function without region parameters (it passes empty regions to the function itself, so a function with `(alloc r)` cannot be a value yet). The thunk evaluates the function's `:pre`, stops the program if it is false, calls the trusting copy of the function, and translates the error number into the order of the error types by their text. A call through a value is indirect.

**`:pre` in a call through a value.** Where a value is called, nothing is known about the function, and there is no place to prove its
`:pre`. So it is evaluated at each such call; if it is false, the program stops (code 7).
Hence the rule: a function with `:pre` can be a value only if its `:pre` is computable (`E-FN-PRE`), that is,
it consists of comparisons under `and`, `or`, `not`, which compare non-negative numbers, parameters of unsigned
types, `(len a)` and `(deref (. p f))` for an unsigned field; `a` is a reference parameter to an array or `str`, or
an array field `(. p f)`; `p` is a reference parameter to a struct. A `defspec` applied to such
parameters and fields is also allowed, if its body is the same kind of condition over its own parameters and applies no other `defspec`.
Arithmetic, signed numbers, `get`, quantifiers are not allowed: a value in a specification is a mathematical integer,
and it cannot be computed exactly with a machine word. A direct call is not affected by this: an unproved `:pre` there
still leads to the defensive copy and is not checked itself.

**Conditions in a function type.** The type `(-> (r…) ((x T)…) (y T) eff :pre P :post Q)` names the parameters and the result and
states `:pre` and `:post` (one of the two is allowed). A definition is a value of such a type only if each condition
the type states is a condition of the definition itself up to the names of parameters and the result (the written forms are compared,
not the meaning); a type without `:pre` still accepts a function with any computable `:pre`. Two such types are equal
if their parts and conditions are equal up to the same; a type with conditions and a type without them are different. A call through a value of
such a type proves `P` on the spot, with the arguments substituted, like a direct call; if proved, the call goes to the trusting
copy and `:pre` is not evaluated; if not proved, it goes to the previous entry, which evaluates it. The meaning of the program does not
depend on this, so `:pre` must be computable here too. After the call, what `Q` says about numeric
fields of structs is known, if the `:post` of each function that became a value of this type is proved; about the result of the call, `Q`
gives nothing yet. The Rust implementation checks the written form and the match, but always calls through the evaluating entry
and does not use the type's conditions.

Not compiled: `(rgn f r…)` and a constructor with fields as values. Macros are expanded before the check (section 7).

**Replacing a function while the program runs** (since 0.28, in `kic`). Definitions are immutable and calls are direct, so what may change is said
where it is defined, by the field `:slot true` (between `:eff` and `:body`) and the effect `dyn`:

~~~lisp
(defn answer :rgn (r) :in ((q (& r request))) :out (a response) :eff (dyn) :slot true
  :body (response 404))          ; until something takes its place

(slot! answer hello)             ; from now on each call of answer, wherever it stands, is a call of hello
(slot! answer answer)            ; its own body again
~~~

`(slot! f e)`: `f` is the name of a function with `:slot true`, `e` a function value of the same type, but for `dyn`, which is the slot's own. It is one
write of a word: calls that run already end as they began, other threads (`par`) see it at their next call. A slot costs a load and a jump that is not
taken. It has no `:pre`, `:post`, `:total` and no type parameters (`E-SLOT`): nothing may be known of what stands there later.

**Loading a function.** `(load-fn T e)` is a function of the type `T` whose machine code is in the array of bytes `e`, compiled after the program was
started:

~~~sh
kic x86_64 world.ki world.kil lib                                   # what the program and the new code both know
kic x86_64 server.ki server with world.kil
kic x86_64 new.ki new.code code 1409286144 with world.kil           # later: main of new.ki gives the function, :out (f T)
~~~

~~~lisp
(try (slot! answer (load-fn (-> (r) ((& r request)) response ()) bytes)) (catch (why u64) (tell why)))
~~~

The file says which library it was made with and the type of its function; they must be those of the program and of `T`, else the error (of type `u64`) is 1. The code
goes to the address given to `kic` (a multiple of 4096; each piece one of its own), into memory of its own that is run and not written; 2: something is there already. `T` may name types of
the program itself only where the program writes the file itself (below): `kic` refuses to make a file for such a type, as another program may mean something else by the name. `load-fn` may stand in the library itself: the library asked for is then that of the program it is part of. Loaded code stays until the program ends. Its author is trusted as the program is: the file is machine code, and `load-fn` looks at what it was made for, not
at what it does.

`(load-key T)` is the number that stands for the type `T` in such a file, a `u64` known when the program is compiled. A program that makes machine code
itself writes the file with it. The file is a head of 64 bytes, numbers of 8 bytes with the lowest byte first, and then the code:

| At | What |
|---|---|
| 0 | `0x3165646f6363696b`, the letters `kiccode1` |
| 8 | the length of the file with its head; the array may be longer |
| 16 | the number of the library the program was made `with`. Without a library: 1 on AArch64, 2 on RISC-V, 3 on x86-64, and 16 more if the program has a `guard`. With one: the same 8 bytes of any file `kic` makes with that library |
| 24 | `(load-key T)` |
| 32 | the address where the file is to lie, its head too: a multiple of 4096 where nothing is yet |
| 40 | the address of the code that is called once, when the file is taken in, and returns the address of the function |
| 48, 56 | 0 |

**How a function is called** (`kic`). Such code is called as any function of Ki is, and calls the functions of the program in the same way. `(fn-addr f)` is the address of the
function `f`, a `u64` that the program writes into the code; `f` is any function value, and what is called is the word it is as a value (with a `:pre`, the entry that evaluates it).
Every value is one word of 8 bytes:

| Value | Its word |
|---|---|
| a number, `bool`, `unit` | itself, extended by its sign or by zeros; the bits of an `f64` or `f32` (the upper half 0), in a register for whole numbers too; 0 or 1; 0 |
| an array, `str`, by reference or `own` | the address of its length, 8 bytes; the elements follow it, each as wide as its type |
| a struct or an enum, and a reference to one | the address of its bytes: the fields in order, each at a multiple of its own width (arrays, references and `own` are words of 8 bytes); an enum begins with its number of 4 bytes. Of one that was given by value only the bytes may be read |
| a reference to a number | the address of its bytes |
| a function | the address of its code |

| | x86-64 | AArch64 | RISC-V |
|---|---|---|---|
| parameters 1 to 8, in the order of `:in` (regions are not passed) | `rax rbx rsi rdi r8 r9 r10 r12` | `x0` … `x7` | `a0` … `a7` |
| the result | `rax` | `x0` | `a0` |
| the error: 0, or the address of two words, the number of its type and its value | `rbx` | `x1` | `a1` |
| as they were when it returns | `rbp rsp` | `x19` … `x24`, `x27`, `x29`, `sp` | `s0`, `s2` … `s7`, `s10`, `tp`, `sp` |
| where free memory begins: for arrays and `new`; for structs and enums; where the latter ends | `r15`, `r14`, `r13` | `x28`, `x26`, `x25` | `s11`, `s9`, `s8` |

- With more than 8 parameters all of them are on the stack, 16 bytes each, the last one lowest, at `sp` where the code begins (on x86-64 above the address to return to). The caller takes them off.
- All other registers, those of the floating point too, may be changed by any call. On AArch64 and RISC-V `sp` is a multiple of 16.
- Code that is called returns 0 as the error if it has none, also where its type names no errors. An error of a function it calls it may hand on as it is.
- The registers of free memory hold for the whole program: code leaves them as they are, and as a function it calls leaves them. It must not put back the old value of the first after a call
  of a function that makes memory in a region given to it: that memory would be given away again.
- A struct that a function returns lies where free memory was. Copy what is needed of it before the next call.

`kic` does not see what such code does. What the functions it calls may do (their effects) belongs into the type `T`. It may change the elements of an array it is given, but it must not put another array in the place of one in a field, nor change the length of one.

---

## 10. Examples

### 10.1. A specification, a lemma by induction, a loop with an invariant

~~~lisp
(defspec count                       ; how many times x occurs among the first n elements
  :in   ((a (arr u8)) (n int) (x u8))
  :out  (c int)
  :pre  (and (<= 0 n) (<= n (len a)))
  :dec  (n)
  :body (if (= n 0)
            0
            (+ (count a (- n 1) x)
               (if (= (get a (- n 1)) x) 1 0))))

(deflemma count-bound
  :in   ((a (arr u8)) (n int) (x u8))
  :pre  (and (<= 0 n) (<= n (len a)))
  :post (and (<= 0 (count a n x)) (<= (count a n x) n))
  :dec  (n)
  :body (do (unfold (count a n x))
            (if (= n 0)
                ()
                (use count-bound a (- n 1) x))))    ; induction step

(defn count-byte
  :rgn  (r)
  :in   ((a (& r (arr u8))) (x u8))
  :out  (c u64)
  :eff  ()
  :post (= c (count a (len a) x))
  :body
  (do (unfold (count a 0 x))
      (loop ((i (the u64 0)) (acc (the u64 0)))
        :inv (and (<= i (len a)) (= acc (count a i x)))
        :dec ((- (len a) i))
        (if (= i (len a))
            acc
            (do (use count-bound a i x)             ; acc <= i < len, so acc+1 does not overflow
                (unfold (count a (+ i 1) x))
                (recur (+ i 1)
                       (if (= (get a i) x) (+ acc 1) acc)))))))
~~~

Without `use count-bound`, `(prove count-byte)` returns `W-PROOF-UNPROVED` of kind `overflow` on the node
`(+ acc 1)` with the goal `(<= acc 18446744073709551614)`. The lemma here is not decoration: without it, the absence of overflow cannot be proved.

### 10.2. A resource, an arena and errors

~~~lisp
(defn count-lines
  :rgn  (p)
  :in   ((path (& p str)))
  :out  (n u64)
  :eff  (fs (err io-error) (err oom))
  :body
  (region r                                         ; removes (alloc r)
    (let ((f (fs-open path)))                       ; f : file, linear
      (let ((data (try (borrow! f fb ((rgn fs-read-all r _) fb))
                    (catch (e io-error) (do (fs-close f) (raise e)))
                    (catch (e oom)      (do (fs-close f) (raise e))))))
        (do (fs-close f)                            ; f is used exactly once on each path
            (count-byte data 10))))))               ; u64 leaves the region, data does not
~~~

The signatures of the functions used are all one needs to know to read this code:

~~~lisp
(deftype io-error :body (struct (code i32)))
(deftype file :tag "fd" :univ lin :body (struct (fd i32)))
(extern fs-open     :rgn (p)   :in ((path (& p str)))            :out (f file)            :eff (fs (err io-error)))
(extern fs-read-all :rgn (r b) :in ((f (&! b file)))             :out (d (& r (arr u8)))  :eff (fs (alloc r) (err io-error) (err oom)))
(extern fs-close               :in ((f file))                    :out (u unit)            :eff (fs))
~~~

Remove any `catch` and you get `E-LIN-ESCAPE` on `fs-read-all` with a ready `wrap` edit.

### 10.3. Bare metal: a UART driver

~~~lisp
(deftype uart :body (struct (thr u8) (ier u8) (fcr u8) (lcr u8) (mcr u8) (lsr u8)))   ; a 16550

(defn uart-putc
  :rgn  (d)
  :in   ((u (&! d uart)) (c u8))
  :out  (r unit)
  :eff  ((mmio d) div)                              ; wait for readiness with no upper bound
  :body
  (loop ()
    (if (= (bit-and (mmio-load (. u lsr)) 32) 0)
        (recur)
        (mmio-store (. u thr) c))))

(defn main :in () :out (code u64) :eff (dev div)
  :body (device d (u uart 268435456)                ; 0x10000000 on the machine virt of qemu
          (do (uart-putc u 104) (uart-putc u 105) 0)))
~~~

Neither `heap` nor `alloc` is in the type: the driver needs no allocator. `div` states honestly that the loop
may not end; `:dec` would require an attempt counter and `(err timeout)`. Only `main` names the address, and only it
has `dev`. `kic riscv64-virt` makes it a program with no operating system (`examples/virt/`, docs/kic.md).

### 10.4. An editing session

The agent wrote `clamp` without a precondition:

~~~lisp
(define (defn clamp :in ((x i64) (lo i64) (hi i64)) :out (r i64) :eff ()
          :post (and (<= lo r) (<= r hi))
          :body (if (< x lo) lo (if (> x hi) hi x))))
; => (result :hash #9c1fk2 :status checked :diags ())
(prove $)
; => (proof :hash #9c1fk2 :status unverified :obligations 1 :proved 0
;      :diags ((diag :code W-PROOF-UNPROVED … :kind post :goal (and (<= lo r) (<= r hi)) …)))
~~~

The postcondition does not follow: when `lo > hi` it is false. The agent adds a precondition, proves and publishes:

~~~lisp
(set-field (@ #9c1fk2) :pre (<= lo hi))
; => (result :hash #4hd7pa :status checked :was #9c1fk2 :diags ())
(prove $)
; => (proof :hash #4hd7pa :status verified :obligations 1 :proved 1 :diags ())
(bind clamp #4hd7pa)
; => (bound clamp #4hd7pa)
~~~

After that, edits go by name and are protected from races by the base version:

~~~lisp
(tx :base #4hd7pa (replace (@ clamp :body 2) lo))
; => (result :hash #… :status checked :was #4hd7pa :bound (clamp) :diags ())
~~~

The agent neither wrote nor counted a single parenthesis outside the small argument subtrees.

---

## 11. Contested decisions and alternatives

**1. "A syntax error is impossible" holds only at the store level.** The model still emits the
argument of an operation (`tree`) as serialized text and can fail to close a bracket. Operations
keep fragments small and the error local. Only grammar-constrained decoding (the grammar is small
enough for that) or passing trees as nested JSON arrays in tool calls removes the problem fully.
The alternative is text as the primary representation, with a formatter. It is simpler for people
and for existing tools, but it loses node addressability.

**2. The proof format is the riskiest part.** The choice: certificates for a decidable fragment
plus explicit steps. Alternatives:
- *SMT with triggers, as in Dafny/F**: much less to write, but checking is unstable (timeouts, "broke after an unrelated edit"), and the trusted base is the whole solver. For an agent, instability is worse than verbosity.
- *Dependent types and proof terms, as in Lean*: the kernel is smaller and more expressive (here the proof obligation generator goes into the kernel, which is thousands of lines, not hundreds), but proofs about programs with memory and effects become heavy, and the language stops being small.
- Open question: is a fragment without nonlinear arithmetic and bit vectors enough? Library lemmas for multiplication and a separate certifiable procedure for bit operations will probably be needed.

**3. "Proofs instead of tests" is not complete.** A proof guarantees conformance to the
specification, but not that the specification says what was intended. I recommend adding a field
`:examples`: concrete input/output pairs, evaluated during checking. This tests the contract, not
the code. Besides, `extern` and the code generator stay unproven; a verified compiler in the
spirit of CompCert is a separate project.

**4. Linear types, not affine.** Linearity forbids forgetting to close a resource and needs no
implicit destructors, but it makes code verbose and conflicts with errors (the rule
`E-LIN-ESCAPE`, the manual `catch` in 10.2). The Rust alternative is affine types with `Drop`:
shorter, but code appears that is not in the tree. A compromise is the form
`(defer x cleanup body)`, which writes the cleanup explicitly once for all paths; it is worth
adding if 10.2 turns out to be typical. Memory of the heap needs none of this since 0.36: `kic` frees it on an error (section 5).

**5. Overflow is a proof obligation by default.** Every `+` needs a proof. This is the main
source of proof load in ordinary code. Alternatives: checked arithmetic with `(err overflow)` by
default, or wrapping by default. The strict option was chosen, because for a machine author adding
`use` is cheaper than for a human, and silent overflow is a classic hole.

**6. Effects are labels without handlers.** Algebraic effects (Koka, Effekt) would give dependency
injection, generators and async through one mechanism, but they need continuations and fit poorly
with linearity and bare metal. The alternative from the other side is capability values, as in
Austral: an effect is a linear argument. It is even simpler, but it clutters signatures and cannot
express `div`/`admit`.
Since there are no handlers, there is no built-in concurrency either; linearity leaves room for it (passing ownership between tasks), but it is not designed.

**7. Closures without hidden parts, and no type classes.** Both are hidden mechanics (environment capture, instance
lookup). A closure (0.39.0) is an argument and never a value: so nothing of it is kept, no region or effect has to be written for it, and the function
that takes it is compiled for it. One that is kept (0.42.0) is a value of a type declared for that, which is an enum of the closures of the program: its size is known, what it holds is
copied and checked as in any enum, and the proofs and `ki-check` see a `match`. The price: the whole program must be there when it is compiled. Type classes: explicit dictionaries.

**8. Regions are explicit in signatures.** ML Kit infers them fully, but then the type of a
function depends on its body, and locality is lost. The choice: inference inside the body,
explicitness at the boundary. A known weakness of arenas is that long-lived regions accumulate
garbage; the remedy is `own` for data with an individual lifetime.

**9. Hash of the expanded core, names outside the hash, structural types.** Consequences: two
agents that wrote the same function independently get one hash (good), but two types that
*happen to match* also become one type (hence `:tag`). An edit of a macro does not change code
already expanded; an explicit operation to re-expand dependents is needed. Printing error messages
needs a reverse mapping from hashes to names, and one hash can have several names.

**10. Hot swapping only through `slot`.** SBCL lets you redefine anything; here that contradicts
immutability and locality, so mutability is gathered in declared points with the effect `dyn`.
This is in essence global state, even if visible in types; it is the only departure from the
point "no global state". Replacing the data structure of live objects is not solved at all.

**11. "Fits in the context" applies to the language, not the library.** The core is small, but the
standard library will not be. The bet is that the agent does not remember the library but queries
it through `find` by signature; contracts make such a search precise. Without training examples
the model will know the rules but not the idioms; a short set of canonical patterns (like
section 10) is still needed in the context.

**12. Totality by default.** Requiring `:dec` for every recursion and loop is costly for server
loops and for waiting on devices (10.3). The alternative is `div` by default and totality only
for logic. The strict option was chosen: `div` in a type is a useful signal, and adding it is
cheap.

**13. Interrupts as events; a handler shares only words.** A handler that runs in the middle of the program would share
mutable state with it, which linear values and unique borrows do not allow without locks. With no operating
system Ki waits for an interrupt (`hw-wait`) and then asks the controller what came: an event loop, checked like
any loop. The cost is latency while the program is busy. Where that is too much, the program has a function
`(publish (defn interrupt :in ((cause u64)) :out (r unit) :eff (dev) :body …))` and turns it on with `(hw-irq 1)`.
It is an ordinary function, found by its name as `main` is, and nothing can refer to the program's data from it: it
has no arguments but the cause, no regions, no memory of its own to give away. What the two have in common are 512
words, each read or changed in one step (`hw-get`, `hw-swap`, `hw-add`), and the devices. With no effect but `dev` it
ends. Preemption of programs is done by the scheduler of the OS, not by the language.

---

## 12. Status and plans

### What there is

- **The Rust implementation** (`old/rust/`, see README.md) was the first: the content-addressed store, tree
  edits, checking of types, effects, linearity and regions, proofs, and compilation (Cranelift) for the machine
  it runs on. It is frozen at 0.7; what it answered is kept as the expected answers of the tests.
- **`kic`** (`compiler/kic.ki`) is a compiler for Ki written in Ki. It checks the language (the few differences from the Rust
  implementation are in [docs/kic.md](docs/kic.md)), proves lemmas and conditions, emits machine code for AArch64, RISC-V (RV64) and
  x86-64, and compiles itself. It knows no operating system and no board: how a program begins, asks for memory and stops, and where
  everything lies, is in a file of the library for each system (`lib/linux-start.ki`, `lib/virt-start.ki`, ...), and the calls of Linux are
  ordinary functions of `lib/linux.ki` over one way out, `os-call`.
- **`ki-check`** (`proof/`, in Lean, [docs/trust.md](docs/trust.md)) is a checker that is itself proved: it shows again each check that `kic`
  left out, that the machine code does what the source says, and that types, regions, unique references, owners and effects are right. `kic` and `kis` are confirmed by it whole, for the three processors.
- **`kis`** (`compiler/kis.ki`, [docs/kis.md](docs/kis.md)) keeps the store and runs its operations — the edits,
  the queries, `prove`, macros — in Ki, calling `kic` to check and hash. The build needs no Rust.
- The language already has device access (`device`, `mmio-load`, `mmio-store`, the effects `dev` and `(mmio r)`; example 10.3
  sends a byte to a UART without an OS), function values, macros, errors and regions.

### What the language still lacks

1. **More of the library**, as programs ask for it.

### What is not a part of the language

Boards, drivers, how much memory a machine has, HTTPS, mathematics and strings: files of the library, or of the system that uses the language.
A new system is a file `NAME-start.ki` (docs/kic.md, "The target is ARCH or ARCH-SYSTEM").

The agent operating system is a separate project that depends on the language: drivers (UART, disk, network),
the network stack, snapshots of the world, journals and the agent loop belong there.
