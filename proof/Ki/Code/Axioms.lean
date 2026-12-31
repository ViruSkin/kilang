import Ki.Code.Heaps
import Ki.Code.Arrays
import Ki.Code.GrowX86
import Ki.Code.GrowArm
import Ki.Code.GrowRv
import Ki.Code.PrintX86
import Ki.Code.PrintArm
import Ki.Code.PrintRv
import Ki.Code.Checked
import Ki.Code.Threads
import Ki.Ends
import Ki.Code.DotI8
import Ki.Code.DotQ8
import Ki.Code.DotQ8Arm
import Ki.Code.DotQ8Rv
import Ki.Code.DotQ4
import Ki.Code.DotQ4Arm
import Ki.Code.DotQ4Rv
import Ki.Code.DotGguf
import Ki.Code.DotGgufArm
import Ki.Code.DotGgufRv
import Ki.Code.DotQ2k
import Ki.Code.DotQ45k
import Ki.Code.DotQ6k
import Ki.Code.DotQ1
import Ki.Code.DotQ20
import Ki.Code.DotI8Arm
import Ki.Code.DotI8Rv
import Ki.Code.DotF32
import Ki.Code.DotF32Arm
import Ki.Code.DotF32Rv
import Ki.Code.DotF64
import Ki.Code.DotF64Arm
import Ki.Code.DotF64Rv
/-! What the theorems about the machine code rest on: nothing but the axioms of Lean itself. -/
#print axioms Ki.Code.code_right
#print axioms Ki.Code.Threads.par_any
#print axioms Ki.checked_ends
#print axioms Ki.Vec.dot_i8_x86
#print axioms Ki.Vec.dot_i8_arm
#print axioms Ki.Vec.dot_i8_rv
#print axioms Ki.Vec.dot_f32_x86
#print axioms Ki.Vec.dot_f32_arm
#print axioms Ki.Vec.dot_f32_rv
#print axioms Ki.Vec.dot_f64_x86
#print axioms Ki.Vec.dot_f64_arm
#print axioms Ki.Vec.dot_f64_rv
#print axioms Ki.Vec.dot_q8_x86
#print axioms Ki.Vec.dot_q8_arm
#print axioms Ki.Vec.dot_q8_rv
#print axioms Ki.Vec.dot_q4_x86
#print axioms Ki.Vec.dot_q4_arm
#print axioms Ki.Vec.dot_q4_rv
#print axioms Ki.Vec.dot_gguf_x86
#print axioms Ki.Vec.dot_gguf_arm
#print axioms Ki.Vec.dot_gguf_rv
#print axioms Ki.Vec.dot_q2k_x86
#print axioms Ki.Vec.dot_q45k_x86
#print axioms Ki.Vec.dot_q6k_x86
#print axioms Ki.Vec.dot_q1k_x86
#print axioms Ki.Vec.dot_q20_x86
#print axioms Ki.Vec.axpby_x86
#print axioms Ki.Vec.axpby_arm
#print axioms Ki.Vec.axpby_rv
#print axioms Ki.Vec.vaxpby_x86
#print axioms Ki.Vec.vaxpby_arm
#print axioms Ki.Vec.vaxpby_rv
#print axioms Ki.Vec.move_x86
#print axioms Ki.Vec.move_arm
#print axioms Ki.Vec.move_rv
#print axioms Ki.Vec.fill_x86
#print axioms Ki.Vec.fill_arm
#print axioms Ki.Vec.fill_rv
#print axioms Ki.Vec.copy_x86
#print axioms Ki.Vec.copy_arm
#print axioms Ki.Vec.copy_rv
#print axioms Ki.Vec.new_array
#print axioms Ki.Vec.free_array
#print axioms Ki.Vec.grow_array
#print axioms Ki.Vec.hold
#print axioms Ki.Vec.fill_copies
#print axioms Ki.Vec.box_take_x86
#print axioms Ki.Vec.box_give_x86
#print axioms Ki.Vec.arr_new_x86
#print axioms Ki.Vec.arr_free_x86
#print axioms Ki.Vec.arr_grow_x86
#print axioms Ki.Vec.arr_fill_x86
#print axioms Ki.Vec.box_take_arm
#print axioms Ki.Vec.box_give_arm
#print axioms Ki.Vec.arr_new_arm
#print axioms Ki.Vec.arr_free_arm
#print axioms Ki.Vec.arr_grow_arm
#print axioms Ki.Vec.arr_fill_arm
#print axioms Ki.Vec.box_take_rv
#print axioms Ki.Vec.box_give_rv
#print axioms Ki.Vec.arr_new_rv
#print axioms Ki.Vec.arr_free_rv
#print axioms Ki.Vec.arr_grow_rv
#print axioms Ki.Vec.arr_fill_rv
#print axioms Ki.Vec.printU64X_writes
#print axioms Ki.Vec.printI64X_writes
#print axioms Ki.Vec.printStrX_writes
#print axioms Ki.Vec.printU64A_writes
#print axioms Ki.Vec.printI64A_writes
#print axioms Ki.Vec.printStrA_writes
#print axioms Ki.Vec.printU64R_writes
#print axioms Ki.Vec.printI64R_writes
#print axioms Ki.Vec.printStrR_writes
#print axioms Ki.Code.run_right
#print axioms Ki.Code.loop_bytes
#print axioms Ki.Code.prints_bytes
#print axioms Ki.Code.heap_bytes
#print axioms Ki.Code.dot_follows
#print axioms Ki.Code.print_follows
#print axioms Ki.Code.heap_follows
#print axioms Ki.Code.real_right
