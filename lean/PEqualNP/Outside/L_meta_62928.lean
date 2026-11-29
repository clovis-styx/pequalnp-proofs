import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62928

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 19]⟩
    ],
    output := 20 }

end PEqualNP.Outside.L_meta_62928

theorem PEqualNP.Outside.L_meta_62928 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 11 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790116 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_62928.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_62928.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
