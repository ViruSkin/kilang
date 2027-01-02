---
name: ki
description: Write, check, run and prove programs in Ki, a Lisp-style language for programs written by AI agents (.ki files, compiled by kic to Linux executables for x86-64, AArch64 and RISC-V). Use for any .ki file, for kic and kis, for reports such as E-TYPE-LITERAL or E-EFF-UNDECLARED, and for :pre, :post, :inv and :dec.
license: Apache-2.0
---

# Writing Ki

Ki is a Lisp with Rust's discipline: types, effects that a function declares, unique and shared borrows,
regions for memory, and proofs that remove run-time checks. Every program is a file of definitions with
a `main`. `SPEC.md` section 0 is the quick reference: read it once, and search the rest of `SPEC.md` by
heading rather than reading it whole. This page adds what you would otherwise learn from failed builds.

## The loop

1. Write the file. Each definition is `(defn ...)`, defined before it is used.
2. `kic check prog.ki` prints nothing and exits with 0 when every definition checks with no warning. Otherwise it
   prints `(rejected :diags ((diag :code E-... :line L :column C :msg ...)))` or `(report ...)` for warnings.
   It names the first error of each function, in one answer; none follows from another, so fix them all and check again.
   For an error of parentheses read `:hint`, if there is one: it names the place by the indentation of the lines, so indent as you write. Other errors may have it too, when the lines say that a `)` stands in the wrong place.
3. `kic run prog.ki ARGS...` compiles for this machine and runs it at once; its exit code is `main`'s result.
   A long program is built faster with `kic TARGET prog.ki OUT again`: from the second time on only what changed is compiled (it keeps `OUT.kept`);
   `again names why` puts names into it and says why a function was compiled anew. `kic … times` in its place builds all and says which functions took the longest;
   `kic … regs` says which large functions have their variables in registers on x86-64 and what keeps the others from it.
4. `kic x86_64 prog.ki out` (or `arm64`, `riscv64`) writes an executable. No other tool is needed.
5. Where you are unsure what a name or a node is, `kic check prog.ki LINE COL` prints what is in scope there and
   the type of the node.

`(import NAME)` finds `lib/NAME.ki` next to the program or above it, then `NAME.ki` in the directories of
`KI_LIB` (installed: `~/.local/lib/ki`). An installed `kic` finds its own modules by itself; `KI_LIB` is for those that lie elsewhere.

Never make a report go away by changing what the function promises: do not add `admit`, drop a `:post`, or
declare effects the code does not have. If you cannot meet a contract, say which goal is open and why.

## A whole program

```lisp
; count.ki: how often each word of a file occurs
(import text strs map file)

(defn main :in () :out (code u64) :body
  (region g
    (let words (strs-words g (file-read g (file-arg g 1))))
    (strs-sort words)
    (let t (text-new g))
    (loop ((i 0) (n 1))
      (let w (list-get words i))
      (cond ((>= (+ i 1) (list-len words)) (text-add t w) (text-add t " ") (text-add-u64 t n))
            ((text-eq w (list-get words (+ i 1))) (recur (+ i 1) (+ n 1)))
            (else
              (text-add t w) (text-add t " ") (text-add-u64 t n) (text-add t "\n")
              (recur (+ i 1) 1))))
    (text-add t "\n")
    (text-out (text-done g t))
    0))
```

`kic run count.ki FILE` prints each word and how often it occurs. The library has text, lists, files, exact decimals, dates, matrices, statistics, random numbers, JSON, HTTP and more
(`lib/README.md`); use it instead of writing these again.

**Write flat.** A body (`:body`, `let`, `loop`, `region`, an arm of `cond` or `match`, `when`, `do`) is several forms done in order, and
`(let x e)` in it names `e` for the rest of it: no nesting, few parentheses to count. `(cond (c a…) … (else z…))` instead of nested `if`s.
`(f g x)` takes the memory of the result in the region `g`. In `lib/` and `examples/` you will also find the older nested style.

**Leave out what the compiler finds**: `:eff` (the effects are those that the body has; write it where you want the promise kept) and `:rgn`, with the
regions of borrows: `(& str)`, `(&! (arr u64))`. Name a region only to say that two things are of the same, `(& r str)` in a parameter and in the
result, or that the result is made in the region the caller gives: `:out (a (&! g (arr u64)))`, called `(f g n)`.

**Run `kic` instead of checking in your head**: it says the line, the column and what was expected.

## Rules that cause most rejections

- **Fixed shape.** `(defn NAME :in ((x T)...) :out (r T) :body e...)`, with
  `:rgn (r...) :gen ((a val)...)` before `:in` and `:eff (...) :pre p :post q :dec (m)` after `:out` where wanted, in this order. `:in ()` is written even when empty.
  There is no limit you will meet.
- **Any order.** Functions and types may stand in any order and name each other. Only a macro stands before its uses.
- **A macro is Ki too**: its body may call any function of the program or a module (strings, arrays, lists, `f64`), computed while compiling. `(tree-str t)` gives the string an argument holds, `(str-tree s)` a tree from a string, `(quasi … (unq e) …)` builds the code.
  A macro of a module is seen only where that module is imported (directly or through another): a module that calls one must have its own `(import NAME)`.
- **A number takes its type from its use**: in `(+ x 1)`, as an argument, and in `let` and `loop` from what the variable meets, as in `(loop ((i 0)) ... (< i (len a)) ...)`.
  A variable that meets only numbers written out (a counter compared with `3`) or only a `cast` needs `(the u64 0)`; else `E-TYPE-LITERAL`. `true` and `false`
  need nothing. `(let ((a e1) (b e2)) ...)` binds several names at once.
- **No unary minus**: `(- 0 a)`. Negative literals are written `-4`.
- **`if` always has an else** and takes one form in each branch; `when` and `cond` take several and need no else. In `(do e1 ... en)` every value but the last is `unit`.
- **Effects, if written, are exact.** `E-EFF-UNDECLARED` names the one to add and, in `:in`, the function; one answer has them all, up to `main`. `W-EFF-UNUSED` means one is declared that
  never happens: remove it. `div` is needed only by a loop or recursion without `:dec`; with a correct `:dec` it is
  not; a loop that ends on a flag or at the end of input has no measure and needs `div`. `new-arr` needs
  `(err oom)`; a `region` needs nothing, only `box` and arrays on the heap need `heap`. Each extern's declaration names its effect: `print-*` are `io`. Files, sockets, the clock and the arguments (`os-open`,
  `os-read`, `os-clock`, `os-arg`, ...) are functions of the module `linux`: `(import linux)`; effects `fs`, `div`, for the arguments `dev`.
  Directories and the rest: `os-mkdir`, `os-rmdir`, `os-rename`, `os-stat` (an `os-info`), `os-chmod`, `os-touch`, `os-symlink`, `os-cwd`; `os-run` runs a program with its output into a file, `(os-ram)` is a file in memory for that, `file-rest` reads it.
  A program that runs beside this one: `(os-launch cmd n env ne dir in out err)` gives its number, `os-pipe` its input and output, `os-wait` how it ended, `os-proc` a file for `os-poll-all`.
  `os-launch-as` gives it more open files, another name or a session of its own. Ctrl-C and other signals to this program: `(os-heed 18446744073709551615 (shl 1 2))` gives a file for `os-poll-all`, `os-heard` the signal.
  Sockets in one loop: `net-begin`, `os-no-wait`, `os-poll-all`; `net-shut` when all is written.
- **Arrays live in regions, behind borrows.** `(region g ...)` + `(new-arr g n init)` gives `(&! g (arr T))`.
  Pass it to a reader with `(borrow a r (f r))`, to a writer with `(borrow! a w (f w))`, or directly (`(f a)`
  lends it for the call). A function that takes one: `:in ((a (& (arr T))))`.
- **Struct fields only through a borrow**: `(borrow p b (deref (. b x)))` reads, `(borrow! p b (set! (. b x) 1))`
  writes. `(. p x)` on a value is an error. Values of a struct are taken apart with `match`.
- **Enums**: `(deftype shape :body (enum (circle u64) (rect u64 u64) (empty)))`; build `(shape.circle 5)`,
  nullary without parentheses `shape.empty`; `match` lists every variant or has `_`.
- **The heap**: `(box e)` makes an `(own T)`, `(unbox x)` takes the value back; a value that holds one is used exactly
  once, or thrown away with `(drop x)`; when an error passes it, `kic` frees it.
- **Collections**: `(list-new g "")` (module `list`) and `(dict-text g (the u64 0))` (module `dict`) grow and hold anything that is
  copied, strings too; the strings must live as long as the collection (its region, or one opened outside it); copy one of an inner region first: `(text-part g s 0 (len s))`.
  Trees and other values with an `own` go in an `(own-list T)` (module `own-list`). `(at a i)` borrows an element of an array of structs.
- **Closures** are arguments: `(list-each l (fn (x) (list-push m (+ x k))))`; a parameter that takes one has the type `(fn (T...) R)`, with no effects named.
  They see and change the variables around them. To keep one (in a variable, a struct, a list, a result), declare a type:
  `(deftype handler :rgn (r) :body (fn ((& req)) (& r str)))`, make it with `(handler (fn (q) ...))`, call it with `(h q)`; it copies what it takes, so no `&!` and no `own`.
  There are no type classes: pass the comparison or the addition.
- **Names share one space.** Words of the language (`dot`, `split`, `par`, type names such as `u8`) cannot name a
  variable; a module's definitions carry its name in front (`buf-put` in `buf`). Pick another name on a
  "reserved" or shadowing error.
- **Strings** are `(& r str)`, read byte by byte with `get`. A literal has no `\u` escape: write the UTF-8 itself.
- **Externs** are declared with `publish` in the file (or module) that uses them; the list is in `SPEC.md`
  section 0, "Running". A failed system call returns a value above `i64::MAX`.
- **Standard input** is descriptor 0: `(os-read 0 buf at n)` into a `(&! g (arr u8))`, in a loop until it
  returns 0 (the end) or a value above `i64::MAX` (an error). `lib/vec.ki` has `bvec-read` for a whole file, and
  `lib/buf.ki` an output buffer for many small writes.
- **A struct that holds arrays** is made only in place, `(new r (state a b 0))`; a field may be such a struct too, its constructor written right there: `(new r (model 1 (map ks 0 vs 0)))`; `(. m voc)` lends it.
- **Several results**: return a struct, `(deftype pair :body (struct (a u64) (b u64)))`, built `(pair x y)` and
  taken apart with `(match p ((pair x y) ...))`; or let the function fill an `&!` array of counters.

## When a program stops

Overflow in `+ - *`, division by zero, an index out of an array, a `cast` that does not fit: the program stops
with exit code 3 and writes `ki: stopped (exit 3) at line N` (the line of the form) to standard error.
`ki: out of memory (exit 3) at line N` means the memory for struct values or `box` ran out. An error that `main`
raises and does not catch exits with 1. Use `+%`, `-%`, `*%` and `cast%` where wrapping is meant.

To promise that a function never stops, write `:total true` after `:eff`. kic then refuses it (`E-TOTAL`, with the
line) until every check in it is proved, and it may only call `:total` functions, each where its `:pre` is proved;
no calls through function values, no `div`. Running out of memory is still allowed; `:total memory` forbids that too: no `box`,
no `split`, no recursion but inside a `guard`, `oom` caught or declared, calls only of `:total memory` functions. Bound the parts of a sum:
`(mod x 1000)`, an `if` on the value, `:pre`, or `:post` of a call whose result is bound with `let`.

## Errors as values

An error is a value of a declared type, raised with `raise` (the effect `(err T)`); `try` with
`catch` removes the effect. Running out of memory in a region is the error `oom`. A branch of `par`, the body of
`split` and of `slice` cannot raise: catch inside them. `(par-raise oom a b)` (`(import par)`) raises the error of a branch when both are done; `(raise (oom))` raises `oom`.

## Proofs (optional)

A program needs no proofs: whatever is not proved stays a run-time check. Proofs remove checks and make
promises: `:pre` (callers prove it), `:post` (the function proves it, callers get it), `:dec` (a measure that
decreases at each `recur`), and `:inv` on a loop (holds at every iteration). Inside, `(assert p)` proves a step
and keeps it as a fact; `(use lemma a...)`, `(unfold (f a...))`, `(admit p)` (an effect: a hole you must not
leave) are in `SPEC.md` section 6.

- What holds of every value of a type is written once, after the type: `(defspec ok-t :in ((x T)) :out (r bool) :inv true
  :body p)`. Each function after it with a parameter of type `(& r T)` or `(&! r T)` has `(ok-t x)` in `:pre`, and for `&!` in
  `:post`. A loop that writes to `x` still needs `:inv (ok-t x)`.
- A function that writes through `&!` says what it did with `old`: `:post (= (deref (. c n)) (+ (old (deref (. c n))) 1))`.
  `(old t)` is what `t` was when the function was called; it stands in `:post`, `:inv` and `assert`. Callers know only
  what `:post` says, so name the fields that stay as well: `(= (deref (. c k)) (old (deref (. c k))))`.

- `(defind D :in (...) :body ((RULE ((x T)...) CONDITION (D term...))...))` defines a condition by rules ("there is a way from a to b"); `(use D.RULE a...)` applies one,
  `(match (D a...) ((D.RULE x...) proof)...)` in a lemma goes through them, `:dec ((D a...))` is the induction (`SPEC.md` section 6).
- `kic check prog.ki prove` reports what is not shown: each step of a proof, and each check that stays in the program. `:goal` is what must hold there, `:known` what is known of the names in it,
  `:fix` what to write (mostly a condition to copy into `:pre`). `E-TOTAL` has the same fields. Then it prints the proof of the last definition: `(proof :obligations N :proved M :checks C
  :left-out L)`, where `left-out` counts the checks removed because they were proved.
- `kic x86_64 prog.ki out doubt` keeps the proved checks in the program: `ki: the prover was wrong (exit 4) at line N`
  means that an `admit` is false or that kic has a bug (report it). Good for running tests.
- `kic check prog.ki trust` lists what the program takes on trust: each `admit` and `device`, with its line. Show
  it to whoever relies on the program; avoid `admit` where a `:pre`, an `if` or an `:inv` can prove the same
  (docs/trust.md).
- The solver is linear arithmetic with equality. A product of two unknowns is mostly opaque: for a matrix row
  keep the start of the row `ro`, add the row length to it each time, and check once that the row fits,
  `(<= (+ ro n) (len a))`; then `(get a (+ ro j))` with `j < n` needs no check.
- A loop counter's bound is not known inside the loop unless the loop's test or an `:inv` says it.
- A value behind `&!` is unknown at every read; floats are opaque.

## Speed

- `kic` keeps every variable on the stack and checks every index it cannot prove. For hot loops, prove the
  bounds (above), and prefer the built-in vector forms: `(dot a b)` over `f32` or `i8`, `(dot a i b j n)` over
  parts, and `(dot a i sa si b j sb sj n)` for Q8_0 (`a` of `i8`) and Q4_0 (`a` of `u8`) blocks of 32 with scales,
  `(dot f o t b j sb sj n)` for blocks of a GGUF file as they are (`t` 2 Q4_0, 3 Q4_1, 8 Q8_0; on x86-64 only 10 Q2_K, 12 Q4_K, 13 Q5_K, 14 Q6_K, 41 one bit, 42 Q2_0).
- Threads: `(par a b)` runs both branches together (each `unit`, no memory taken, no errors raised). To give the
  two branches parts of one array use `(split a k l r (par ...))`; large parts are not copied where the system can move pages. `(slice2 a i n x j m y (par ...))` never copies: `x` is `n`
  elements from `i`, `y` is `m` from `j`; lay the array out so that 8 bytes or more lie between the two (2 elements of `f32`).
- Code that may be wrong or never end: `(try (guard steps mem e) (catch (why u64) …))`: `why` is 1 a stop (index, overflow, …), 2 memory,
  3 steps, 4 stack. `e` only computes: no `io`, and it changes nothing made outside it (`E-GUARD`).
- Changes that are undone if something fails, and data that outlives the program: `(with-live T "path" x body)` of `lib/live.ki`.
- Replace a function while the program runs: `(defn f … :eff (dyn) :slot true :body …)`, then `(slot! f g)` with `g` of the same type; code compiled
  later is taken in with `(load-fn T bytes)`. A program that makes machine code itself writes that file itself: `(load-key T)`, `(fn-addr f)` (the address of a function of the program, for the code to call), the head of the file and the registers are in SPEC.md, section 9.
- `(slice a off n r body)` and `(slice-as f32 bytes off n r body)` view part of an array (or bytes as numbers)
  without a copy; `(map-file r fd off n)` maps a file. Weights of a model are read with these, not copied.
  `a` may be a field, `(slice (. d buf) 0 n h …)`: the other fields of `d` stay usable in the body (`split` too).
- `(f32-axpby y i a x j b n)` (`(import mat)`) is `y[i + k] = y[i + k] a + x[j + k] b` for `k` below `n`: several times quicker than the loop.
  `(f32-vaxpby y i a o x j b n)` is the same with `a[o + k]` for `a`; `(f32-copy y i x j n)` copies `n` numbers of `x` from `j` on to `y` from `i` on;
  `(f32-exps y i x j n w)` is `y[i + k] = e^x[j + k]`, `w` 192 numbers of room for work; one number: `(f32-exp x)` of `float`.
- Parts of arrays of `u64` (module `part`): `(u64-move a to from n)` within one array, `(u64-copy y i x j n)` from another, `(u64-fill a i v n)`. Use them instead of a loop of `set-at`.
- `:inline true` after the name of a `defn` writes a small function in place of its calls: no need of a macro for speed. Not with `:pre`, `:post`, `:dec`, `:gen`, a borrow as result.
- `(get-u64 bytes p)` (`(import bytes)`) is the 8 bytes from `p` on as a number, of shared bytes too; `bytes-copy`, `bytes-move` copy 8 at a time.

## Where to look

| Need | Where |
|---|---|
| syntax, types, effects, arrays, errors | `SPEC.md` section 0 |
| every report code and its fix | `SPEC.md` sections 3, 4, 8 and the `:fixes` in the report |
| proofs, lemmas, `forall`/`exists` | `SPEC.md` section 6, example 10.1 |
| what `kic` can and cannot do, its limits | `docs/kic.md` |
| the store of definitions, edits by address | `docs/kis.md`, `SPEC.md` sections 2 and 8 |
| modules | `lib/README.md`, and the top of each `lib/NAME.ki` |
| whole programs | `examples/echo.ki`, `examples/kj.ki`, `examples/serve.ki`, `examples/llm-serve.ki` |
