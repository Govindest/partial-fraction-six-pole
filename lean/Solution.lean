module

public import Complete

@[expose] public section

/-- The exact matched-real-part assertion formalized from Dunham's Update 1 is false. -/
theorem MO178616Proof.six_pole_disproof : ¬ MO178616Proof.CapturedTarget :=
  MO178616Proof.captured_disproof
