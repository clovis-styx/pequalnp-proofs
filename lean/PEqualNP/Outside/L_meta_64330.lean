import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64330

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩
    ],
    output := 21 }

end PEqualNP.Outside.L_meta_64330

theorem PEqualNP.Outside.L_meta_64330 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18163942 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_64330.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_64330.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
