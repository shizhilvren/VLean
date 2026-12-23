abbrev Wire := Nat → Bool
abbrev Reg := Nat → Bool

abbrev RegState (count : Nat) := Fin count → Bool

def alwaysRegs {count : Nat}
    (next : RegState count → Nat → RegState count)
    (initial : RegState count) (cond : Wire) : Nat → RegState count
  | 0 => initial
  | time + 1 =>
    let prev := alwaysRegs next initial cond time
    if cond (time + 1) then next prev (time + 1) else prev

def postedge (clock : Wire) : Wire
  | 0 => Bool.false
  | time + 1 =>
    if clock time == false && clock (time + 1) == true then
      Bool.true
    else
      Bool.false

def negedge (clock : Wire) : Wire
  | 0 => Bool.false
  | time + 1 =>
    if clock time == true && clock (time + 1) == false then
      Bool.true
    else
      Bool.false

def always (d: Wire) (zero_value:Bool) (cond: Wire) : Reg :=
  fun time =>
    alwaysRegs (count := 1) (fun _ time  => (fun _ => d time))
      (fun _ => zero_value) cond time 0

def «if» (cond: Wire) (then_branch else_branch: Wire) : Wire
  | t =>
    if cond t then
      then_branch t
    else
      else_branch t

theorem always.zero (d: Wire) (zero_value: Bool) (cond: Wire) : always d zero_value cond 0 = zero_value := by
  rfl

theorem always.condition (d: Wire) (zero_value: Bool) (cond: Wire) (t: Nat) (h: 0 < t) : cond t →  always d zero_value cond t = d t := by
  match t with
  | 0 => contradiction
  | time + 1 =>
    intro h_cond
    simp [always, alwaysRegs, h_cond]

theorem always.hold (d: Wire) (zero_value: Bool) (cond: Wire) (t: Nat) (h: 0 < t) : ¬cond t →  always d zero_value cond t = always d zero_value cond (t - 1) := by
  match t with
  | 0 => contradiction
  | time + 1 =>
    intro h_cond
    simp [always, alwaysRegs, h_cond]

theorem alwaysRegs.zero {count : Nat}
    (next : RegState count → Nat → RegState count)
    (initial : RegState count) (cond : Wire) :
    alwaysRegs next initial cond 0 = initial := by
  rfl

theorem alwaysRegs.condition {count : Nat}
    (next : RegState count → Nat → RegState count)
    (initial : RegState count) (cond : Wire) (time : Nat)
    (trigger : cond (time + 1) = true) :
    alwaysRegs next initial cond (time + 1) =
      next (alwaysRegs next initial cond time) (time + 1) := by
  simp [alwaysRegs, trigger]

theorem alwaysRegs.hold {count : Nat}
    (next : RegState count → Nat → RegState count)
    (initial : RegState count) (cond : Wire) (time : Nat)
    (noTrigger : cond (time + 1) = false) :
    alwaysRegs next initial cond (time + 1) =
      alwaysRegs next initial cond time := by
  simp [alwaysRegs, noTrigger]

theorem postedge.post (clk: Wire) (t: Nat) (h : 0 < t ) : clk (t - 1) == false && clk t == true ↔  postedge clk t = Bool.true := by
  cases t
  · contradiction
  · simp [postedge]

theorem postedge.not_post (clk: Wire) (t: Nat) (h : 0 < t ) : ¬(clk (t - 1) == false && clk t == true) ↔  postedge clk t = Bool.false := by
  cases t
  · contradiction
  · simp [postedge]

theorem postedge.zero (clk: Wire) : postedge clk 0 = Bool.false := by
  simp [postedge]


theorem negedge.neg (clk: Wire) (t: Nat) (h : 0 < t ) : clk (t - 1) == true && clk t == false ↔  negedge clk t = Bool.true := by
  cases t
  · contradiction
  · simp [negedge]

theorem negedge.not_neg (clk: Wire) (t: Nat) (h : 0 < t ) : ¬(clk (t - 1) == true && clk t == false) ↔  negedge clk t = Bool.false := by
  cases t
  · contradiction
  · simp [negedge]

theorem negedge.zero (clk: Wire) : negedge clk 0 = Bool.false := by
  simp [negedge]
