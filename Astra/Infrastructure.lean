module

public import Mathlib.Data.Nat.Basic

namespace Astra.Infrastructure

/-- A smoke test for the proof-verification pipeline. -/
public theorem addition_commutes (a b : Nat) : a + b = b + a := Nat.add_comm a b

end Astra.Infrastructure
