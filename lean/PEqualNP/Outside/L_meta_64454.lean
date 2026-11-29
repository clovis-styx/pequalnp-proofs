import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64454

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩
    ],
    output := 20 }

end PEqualNP.Outside.L_meta_64454

theorem PEqualNP.Outside.L_meta_64454 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 11 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18263267 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_64454.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_64454.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
