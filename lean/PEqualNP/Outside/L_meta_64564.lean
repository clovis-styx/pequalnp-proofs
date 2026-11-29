import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64564

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 23]⟩
    ],
    output := 24 }

end PEqualNP.Outside.L_meta_64564

theorem PEqualNP.Outside.L_meta_64564 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 15 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293987 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_64564.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_64564.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
