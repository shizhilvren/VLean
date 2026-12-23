import vc.runtime.Signals

namespace RuntimeTests

example (clock dataSignal : Wire) :
    «always» dataSignal Bool.false (postedge clock) 0 = Bool.false := rfl

example (clock dataSignal : Wire) (time : Nat) :
        «always» dataSignal Bool.false (postedge clock) (time + 1) =
    (if !clock time && clock (time + 1) then dataSignal (time + 1)
             else «always» dataSignal Bool.false (postedge clock) time) := by
    cases previous : clock time <;> cases current : clock (time + 1) <;>
        simp [«always», alwaysRegs, postedge, previous, current]

example : (List.range 6).map
    («always» (fun time => time == 2) Bool.false (postedge (fun time => time % 4 >= 2))) =
    [Bool.false, Bool.false, Bool.true, Bool.true, Bool.true, Bool.true] := by decide

example : (List.range 6).map
    («always» (fun _ => Bool.true) Bool.false (postedge (fun _ => Bool.true))) =
    List.replicate 6 Bool.false := by decide

example : (List.range 6).map
    («always» (fun _ => Bool.true) Bool.false (postedge (fun _ => Bool.false))) =
    List.replicate 6 Bool.false := by decide

example : «always» (fun time => time == 1) false
        (postedge (fun time => time == 1)) 1 = true := by decide

def feedbackNext (input : Wire) (prev : RegState 2) (time : Nat) : RegState 2 :=
    fun index =>
        if index.val == 0 then prev 1 && prev 0 && input time else prev 1

def feedback (input : Wire) : Nat → RegState 2 :=
    alwaysRegs (feedbackNext input) (fun _ => true)
        (postedge (fun time => time % 2 == 1))

example : (List.range 6).map (fun time => feedback (fun time => time < 3) time 0) =
        [true, true, true, false, false, false] := by decide

example : (List.range 6).map (fun time => feedback (fun _ => false) time 1) =
        List.replicate 6 true := by decide

def swapRegs : Nat → RegState 2 :=
    alwaysRegs (fun prev _ index => if index.val == 0 then prev 1 else prev 0)
        (fun index => index.val == 0) (postedge (fun time => time % 2 == 1))

example : (List.range 6).map (fun time => (swapRegs time 0, swapRegs time 1)) =
        [(true, false), (false, true), (false, true),
            (true, false), (true, false), (false, true)] := by decide

end RuntimeTests
