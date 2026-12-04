module

public import PaperLib.AlgebraicTopology.MorseTheory.DiscreteVectorField.Reduction

/-!
# Local Swap Operators `W` and `M` on Homological Discrete Vector Fields

This module defines the local secondary/critical (`W_Σ^Γ X`) and primary/critical (`M_Π^Γ X`)
swap operators on a homological discrete vector field `X = (P, S, C)`, proves exact bijectivity
criteria (`HDVF.isValidW_iff` and `HDVF.isValidM_iff`) characterizing when a swap produces a
valid HDVF, and proves that valid `W` and `M` swaps preserve perfection.

## Main declarations

* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.isValidW_iff`: `W_Σ^Γ X` is an HDVF iff
  `j_Σ ∘ g ∘ i_Γ` is bijective in every degree.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.wOp`: the valid HDVF `W_Σ^Γ X`.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.wOp_isPerfect`: perfection preservation under
  `W`.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.isValidM_iff`: `M_Π^Γ X` is an HDVF iff
  `j_Γ ∘ f ∘ i_Π` is bijective in every degree.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.mOp`: the valid HDVF `M_Π^Γ X`.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.mOp_isPerfect`: perfection preservation under
  `M`.

## References

* A. Gonzalez-Lorenzo, A. Bac, J.-L. Mari, and P. Real, *Allowing cycles in discrete Morse theory*,
  Topology and its Applications 228 (2017), 1–35, DOI `10.1016/j.topol.2017.05.008`.
* R. Forman, *Morse Theory for Cell Complexes*, Advances in Mathematics 134 (1998), 90–145,
  DOI `10.1006/aima.1997.1650`.
* R. Fritsch and R. Piccinini, *Cellular Structures in Topology*, Cambridge University Press
  (1990), DOI `10.1017/cbo9780511983948`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), ISBN `0-521-79540-0`.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology

namespace CellularComplex

variable {F : Type*} [Field F] {K : CellularComplex F}

private lemma spanCells_mono (K : CellularComplex F) {q : ℕ} {A B : Finset (K.Cell q)}
    (hAB : A ⊆ B) {x : K.Chain q} (hx : x ∈ K.spanCells A) : x ∈ K.spanCells B :=
  (K.mem_spanCells_iff B x).mpr (Finset.Subset.trans ((K.mem_spanCells_iff A x).mp hx) hAB)

@[simp]
private lemma coe_blockBoundaryDeg_apply (K : CellularComplex F) (q : ℕ)
    (A : Finset (K.Cell (q + 1))) (B : Finset (K.Cell q)) (x : K.spanCells A) :
    (K.blockBoundaryDeg q A B x : K.Chain q) =
      (K.projCells B (K.boundary (q + 1) x.1) : K.Chain q) := rfl

namespace HDVF

private lemma sum_decomp_sdiff {q : ℕ} {A : Finset (K.Cell q)} (B : Finset (K.Cell q))
    (x : K.spanCells A) :
    (x : K.Chain q) = (K.projCells (A \ B) x.1 : K.Chain q) + (K.projCells B x.1 : K.Chain q) := by
  ext τ
  rw [Finsupp.coe_add, Pi.add_apply, K.coe_projCells_apply, K.coe_projCells_apply]
  by_cases hτB : τ ∈ B
  · have hnot : τ ∉ A \ B := fun h ↦ (Finset.mem_sdiff.mp h).2 hτB
    simp only [hnot, hτB, ↓reduceIte, zero_add]
  · by_cases hτA : τ ∈ A
    · have hmem : τ ∈ A \ B := Finset.mem_sdiff.mpr ⟨hτA, hτB⟩
      simp only [hmem, hτB, ↓reduceIte, add_zero]
    · have h0 : (x.1 : K.Chain q) τ = 0 :=
        Finsupp.notMem_support_iff.mp fun h ↦ hτA ((K.mem_spanCells_iff _ _).mp x.2 h)
      have hnot : τ ∉ A \ B := fun h ↦ hτA (Finset.mem_sdiff.mp h).1
      simp only [h0, hnot, hτB, ↓reduceIte, add_zero]

/-- Restricted secondary/critical reduction block
`j_Σ ∘ g_q ∘ i_Γ : Span Γ →ₗ[F] Span Σ` governing the `W` swap operation. -/
def wSwapMap (X : HDVF K) (q : ℕ) (S₀ Γ : Finset (K.Cell q)) :
    K.spanCells Γ →ₗ[F] K.spanCells S₀ :=
  (K.projCells S₀).comp ((X.gMap q).comp ((K.projCells (X.critical q)).comp (K.inclCells Γ)))

/-- Definitional unfolding of `HDVF.wSwapMap`. -/
lemma wSwapMap_def (X : HDVF K) (q : ℕ) (S₀ Γ : Finset (K.Cell q)) :
    X.wSwapMap q S₀ Γ =
      (K.projCells S₀).comp
        ((X.gMap q).comp ((K.projCells (X.critical q)).comp (K.inclCells Γ))) := by rfl

private lemma wSwapMap_apply_of_subset (X : HDVF K) {q : ℕ} {S₀ Γ : Finset (K.Cell q)}
    (hΓ : Γ ⊆ X.critical q) (w : K.spanCells Γ) :
    X.wSwapMap q S₀ Γ w =
      K.projCells S₀ (X.gMap q ⟨w.1, K.spanCells_mono hΓ w.2⟩) := by
  have hproj : K.projCells (X.critical q) (K.inclCells Γ w) = ⟨w.1, K.spanCells_mono hΓ w.2⟩ := by
    apply Subtype.ext
    ext τ
    rw [K.coe_projCells_apply]
    split_ifs with hτ
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun hm ↦
        hτ (hΓ ((K.mem_spanCells_iff _ _).mp w.2 hm))).symm
  change K.projCells S₀ (X.gMap q (K.projCells (X.critical q) (K.inclCells Γ w))) = _
  rw [hproj]

/-- Restricted primary/critical reduction block
`j_Γ ∘ f_q ∘ i_Π : Span Π →ₗ[F] Span Γ` governing the `M` swap operation. -/
def mSwapMap (X : HDVF K) (q : ℕ) (P₀ Γ : Finset (K.Cell q)) :
    K.spanCells P₀ →ₗ[F] K.spanCells Γ :=
  (K.projCells Γ).comp (((K.inclCells (X.critical q)).comp (X.fMap q)).comp (K.inclCells P₀))

/-- Definitional unfolding of `HDVF.mSwapMap`. -/
lemma mSwapMap_def (X : HDVF K) (q : ℕ) (P₀ Γ : Finset (K.Cell q)) :
    X.mSwapMap q P₀ Γ =
      (K.projCells Γ).comp
        (((K.inclCells (X.critical q)).comp (X.fMap q)).comp (K.inclCells P₀)) := by rfl

@[simp]
lemma mSwapMap_apply (X : HDVF K) (q : ℕ) (P₀ Γ : Finset (K.Cell q)) (p : K.spanCells P₀) :
    X.mSwapMap q P₀ Γ p = K.projCells Γ (X.fMap q p.1 : K.Chain q) := by rfl

/-- Validity characterization for the `W` swap operation (`thm:dvf-operators` part 1):
`W_Σ^Γ X = (P, (S ∪ Γ) \ Σ, (C ∪ Σ) \ Γ)` is a valid HDVF iff
`j_Σ ∘ g ∘ i_Γ : Span Γ →ₗ[F] Span Σ` is bijective in every degree. -/
theorem isValidW_iff (X : HDVF K) (S₀ Γ : ∀ q, Finset (K.Cell q))
    (hS₀ : ∀ q, S₀ q ⊆ X.secondary q) (hΓ : ∀ q, Γ q ⊆ X.critical q) :
    (Γ 0 = ∅ ∧ ∀ q, Function.Bijective
      (K.blockBoundaryDeg q ((X.secondary (q + 1) ∪ Γ (q + 1)) \ S₀ (q + 1)) (X.primary q))) ↔
      ∀ q, Function.Bijective (X.wSwapMap q (S₀ q) (Γ q)) := by
  have hdeg0 : Γ 0 = ∅ ↔
      Function.Bijective (X.wSwapMap 0 (S₀ 0) (Γ 0)) := by
    have hS₀0 : S₀ 0 = ∅ := Finset.subset_empty.mp (X.secondary_zero ▸ hS₀ 0)
    rw [hS₀0]
    constructor
    · intro hΓ0
      rw [hΓ0]
      refine ⟨fun x₁ x₂ _ ↦ Subtype.ext (by
        have hx₁ : (x₁ : K.Chain 0) = 0 := by
          rw [← Submodule.mem_bot F, ← K.spanCells_empty 0]
          exact x₁.2
        have hx₂ : (x₂ : K.Chain 0) = 0 := by
          rw [← Submodule.mem_bot F, ← K.spanCells_empty 0]
          exact x₂.2
        exact hx₁.trans hx₂.symm),
        fun y ↦ ⟨0, Subtype.ext (by
          have hy : (y : K.Chain 0) = 0 := by
            rw [← Submodule.mem_bot F, ← K.spanCells_empty 0]
            exact y.2
          rw [map_zero, Submodule.coe_zero, hy])⟩⟩
    · intro hbij
      ext γ
      simp only [Finset.notMem_empty, iff_false]
      intro hγ
      let v : K.spanCells (Γ 0) := ⟨Finsupp.single γ 1, K.single_mem_spanCells hγ 1⟩
      have h0 : (X.wSwapMap 0 ∅ (Γ 0)) v = 0 :=
        Subtype.ext ((Submodule.mem_bot F).mp
          (K.spanCells_empty 0 ▸ ((X.wSwapMap 0 ∅ (Γ 0)) v).2))
      have hv0 := hbij.1 (h0.trans (map_zero _).symm)
      have h1 : (v.1 : K.Chain 0) γ = 0 := congrArg (fun u : K.spanCells _ ↦ u.1 γ) hv0
      simp [v] at h1
  have hsucc : ∀ q,
      Function.Bijective
        (K.blockBoundaryDeg q ((X.secondary (q + 1) ∪ Γ (q + 1)) \ S₀ (q + 1)) (X.primary q)) ↔
      Function.Bijective
        (X.wSwapMap (q + 1) (S₀ (q + 1)) (Γ (q + 1))) := by
    intro q
    set S := X.secondary (q + 1)
    set P := X.primary q
    set S₀' := S₀ (q + 1)
    set Γ' := Γ (q + 1)
    have hS₀S : S₀' ⊆ S := hS₀ (q + 1)
    have hΓC : Γ' ⊆ X.critical (q + 1) := hΓ (q + 1)
    have hdisjSΓ : Disjoint S Γ' :=
      Finset.disjoint_of_subset_right hΓC (X.disjoint_sc (q + 1))
    have hdisjS₀Γ : Disjoint S₀' Γ' :=
      Finset.disjoint_of_subset_left hS₀S hdisjSΓ
    have hS'eq : (S ∪ Γ') \ S₀' = (S \ S₀') ∪ Γ' := by
      ext τ
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hnot⟩
        · exact Or.inl ⟨h1, hnot⟩
        · exact Or.inr h2
      · rintro (⟨h1, hnot⟩ | h2)
        · exact ⟨Or.inl h1, hnot⟩
        · exact ⟨Or.inr h2, fun h ↦ Finset.disjoint_left.mp hdisjS₀Γ h h2⟩
    rw [hS'eq]
    let φ := X.blockInvEquiv q
    let T : K.spanCells Γ' →ₗ[F] K.spanCells S₀' :=
      X.wSwapMap (q + 1) S₀' Γ'
    have hkey : ∀ (wS : K.spanCells (S \ S₀')) (wΓ : K.spanCells Γ'),
        let u := φ (K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P
          ⟨wS.1 + wΓ.1, Submodule.add_mem _
            (K.spanCells_mono Finset.subset_union_left wS.2)
            (K.spanCells_mono Finset.subset_union_right wΓ.2)⟩)
        K.projCells S₀' u.1 = - T wΓ ∧
        K.projCells (S \ S₀') u.1 =
          wS - K.projCells (S \ S₀') (X.gMap (q + 1) ⟨wΓ.1, K.spanCells_mono hΓC wΓ.2⟩) := by
      intro wS wΓ
      dsimp
      set wΓC : K.spanCells (X.critical (q + 1)) := ⟨wΓ.1, K.spanCells_mono hΓC wΓ.2⟩
      have hu_eq : (φ (K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P
          ⟨wS.1 + wΓ.1, Submodule.add_mem _
            (K.spanCells_mono Finset.subset_union_left wS.2)
            (K.spanCells_mono Finset.subset_union_right wΓ.2)⟩) : K.Chain (q + 1)) =
          wS.1 + (wΓ.1 - X.gMap (q + 1) wΓC) := by
        have hg_def : X.gMap (q + 1) wΓC =
            wΓ.1 - (φ (K.projCells P (K.boundaryStep q wΓ.1))).1 := rfl
        have hstep : K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P
            ⟨wS.1 + wΓ.1, Submodule.add_mem _
              (K.spanCells_mono Finset.subset_union_left wS.2)
              (K.spanCells_mono Finset.subset_union_right wΓ.2)⟩ =
            K.blockBoundaryDeg q S P ⟨wS.1, K.spanCells_mono Finset.sdiff_subset wS.2⟩ +
              K.projCells P (K.boundaryStep q wΓ.1) := by
          apply Subtype.ext
          rw [Submodule.coe_add, K.coe_blockBoundaryDeg_apply, K.coe_blockBoundaryDeg_apply,
            map_add, map_add, Submodule.coe_add]
          rfl
        rw [hstep, map_add]
        have hφS : φ (K.blockBoundaryDeg q S P
            ⟨wS.1, K.spanCells_mono Finset.sdiff_subset wS.2⟩) =
            ⟨wS.1, K.spanCells_mono Finset.sdiff_subset wS.2⟩ :=
          X.blockInvEquiv_blockBoundaryDeg q _
        rw [Submodule.coe_add, congrArg Subtype.val hφS, hg_def]
        abel
      refine ⟨?_, ?_⟩
      · apply Subtype.ext
        have hu' : ∀ τ, (φ (K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P
            ⟨wS.1 + wΓ.1, Submodule.add_mem _
              (K.spanCells_mono Finset.subset_union_left wS.2)
              (K.spanCells_mono Finset.subset_union_right wΓ.2)⟩) : K.Chain (q + 1)) τ =
            (wS.1 + (wΓ.1 - X.gMap (q + 1) wΓC)) τ := fun τ ↦ congrArg (· τ) hu_eq
        ext τ
        rw [Submodule.coe_neg, Finsupp.coe_neg, Pi.neg_apply, K.coe_projCells_apply, hu']
        split_ifs with hτ
        · have hnotS : τ ∉ S \ S₀' := fun h ↦ (Finset.mem_sdiff.mp h).2 hτ
          have hnotΓ : τ ∉ Γ' := fun h ↦ Finset.disjoint_left.mp hdisjS₀Γ hτ h
          have hS0 : wS.1 τ = 0 :=
            Finsupp.notMem_support_iff.mp fun h ↦ hnotS ((K.mem_spanCells_iff _ _).mp wS.2 h)
          have hΓ0 : wΓ.1 τ = 0 :=
            Finsupp.notMem_support_iff.mp fun h ↦ hnotΓ ((K.mem_spanCells_iff _ _).mp wΓ.2 h)
          have hTw : (T wΓ : K.Chain (q + 1)) τ = (X.gMap (q + 1) wΓC) τ := by
            rw [show T wΓ = K.projCells S₀' (X.gMap (q + 1) wΓC) from
              X.wSwapMap_apply_of_subset hΓC wΓ, K.coe_projCells_apply]; simp [hτ]
          rw [hTw]
          simp [hS0, hΓ0]
        · have hTw0 : (T wΓ : K.Chain (q + 1)) τ = 0 :=
            Finsupp.notMem_support_iff.mp fun hm ↦ hτ ((K.mem_spanCells_iff _ _).mp (T wΓ).2 hm)
          rw [hTw0, neg_zero]
      · apply Subtype.ext
        ext τ
        have hu' : ∀ τ, (φ (K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P
            ⟨wS.1 + wΓ.1, Submodule.add_mem _
              (K.spanCells_mono Finset.subset_union_left wS.2)
              (K.spanCells_mono Finset.subset_union_right wΓ.2)⟩) : K.Chain (q + 1)) τ =
            (wS.1 + (wΓ.1 - X.gMap (q + 1) wΓC)) τ := fun τ ↦ congrArg (· τ) hu_eq
        rw [Submodule.coe_sub, Finsupp.coe_sub, Pi.sub_apply, K.coe_projCells_apply, hu',
          K.coe_projCells_apply]
        split_ifs with hτ
        · have hnotΓ : τ ∉ Γ' :=
            fun h ↦ Finset.disjoint_left.mp hdisjSΓ (Finset.mem_sdiff.mp hτ).1 h
          have hΓ0 : wΓ.1 τ = 0 :=
            Finsupp.notMem_support_iff.mp fun h ↦ hnotΓ ((K.mem_spanCells_iff _ _).mp wΓ.2 h)
          simp [hΓ0, sub_eq_add_neg]
        · have hS0 : wS.1 τ = 0 :=
            Finsupp.notMem_support_iff.mp fun h ↦ hτ ((K.mem_spanCells_iff _ _).mp wS.2 h)
          simp [hS0]
    constructor
    · intro hbij
      let ψ := LinearEquiv.ofBijective
        (φ.toLinearMap.comp (K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P))
        (φ.bijective.comp hbij)
      refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
      · rw [← sub_eq_zero]
        set x := x₁ - x₂
        have hx : T x = 0 := by rw [map_sub, h, sub_self]
        let wS : K.spanCells (S \ S₀') :=
          K.projCells (S \ S₀') (X.gMap (q + 1) ⟨x.1, K.spanCells_mono hΓC x.2⟩)
        let w : K.spanCells ((S \ S₀') ∪ Γ') :=
          ⟨wS.1 + x.1, Submodule.add_mem _
            (K.spanCells_mono Finset.subset_union_left wS.2)
            (K.spanCells_mono Finset.subset_union_right x.2)⟩
        obtain ⟨h1, h2⟩ := hkey wS x
        have hψ0 : ψ w = 0 := by
          apply Subtype.ext
          rw [sum_decomp_sdiff S₀' (ψ w)]
          have h1' : K.projCells S₀' (ψ w).1 = 0 := by
            change K.projCells S₀' (φ (K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P w)).1 = 0
            rw [h1, hx, neg_zero]
          have h2' : K.projCells (S \ S₀') (ψ w).1 = 0 := by
            change K.projCells (S \ S₀') (φ (K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P w)).1 = 0
            rw [h2, sub_self]
          rw [h1', h2']
          simp only [Submodule.coe_zero, add_zero]
        have hw0 : w = 0 := ψ.injective (hψ0.trans (map_zero _).symm)
        have hx0 : K.projCells Γ' w.1 = 0 := by rw [hw0, Submodule.coe_zero, map_zero]
        apply Subtype.ext
        ext τ
        rw [Submodule.coe_zero, Finsupp.zero_apply]
        by_cases hτ : τ ∈ Γ'
        · have hnotS : τ ∉ S \ S₀' :=
            fun h ↦ Finset.disjoint_left.mp hdisjSΓ (Finset.mem_sdiff.mp h).1 hτ
          have hS0 : wS.1 τ = 0 :=
            Finsupp.notMem_support_iff.mp fun h ↦ hnotS ((K.mem_spanCells_iff _ _).mp wS.2 h)
          have h := congrArg (fun v : K.spanCells Γ' ↦ v.1 τ) hx0
          simpa [w, K.coe_projCells_apply, hτ, hS0] using h
        · exact Finsupp.notMem_support_iff.mp fun h ↦ hτ ((K.mem_spanCells_iff _ _).mp x.2 h)
      · let u : K.spanCells S := ⟨- y.1, Submodule.neg_mem _ (K.spanCells_mono hS₀S y.2)⟩
        set w := ψ.symm u
        have hw_eq : (w.1 : K.Chain (q + 1)) =
            (K.projCells (S \ S₀') w.1 : K.Chain (q + 1)) +
              (K.projCells Γ' w.1 : K.Chain (q + 1)) := by
          ext τ
          rw [Finsupp.coe_add, Pi.add_apply, K.coe_projCells_apply, K.coe_projCells_apply]
          by_cases hτΓ : τ ∈ Γ'
          · have hnotS : τ ∉ S \ S₀' :=
              fun h ↦ Finset.disjoint_left.mp hdisjSΓ (Finset.mem_sdiff.mp h).1 hτΓ
            simp only [hnotS, hτΓ, ↓reduceIte, zero_add]
          · by_cases hτS : τ ∈ S \ S₀'
            · simp only [hτS, hτΓ, ↓reduceIte, add_zero]
            · have h0 : (w.1 : K.Chain (q + 1)) τ = 0 :=
                Finsupp.notMem_support_iff.mp fun h ↦
                  (Finset.mem_union.mp ((K.mem_spanCells_iff _ _).mp w.2 h)).elim hτS hτΓ
              simp only [h0, hτS, hτΓ, ↓reduceIte, add_zero]
        have hwsub : w = ⟨(K.projCells (S \ S₀') w.1 : K.Chain (q + 1)) +
            (K.projCells Γ' w.1 : K.Chain (q + 1)),
            Submodule.add_mem _
              (K.spanCells_mono Finset.subset_union_left (K.projCells (S \ S₀') w.1).2)
              (K.spanCells_mono Finset.subset_union_right (K.projCells Γ' w.1).2)⟩ :=
          Subtype.ext hw_eq
        obtain ⟨h1, _⟩ := hkey (K.projCells (S \ S₀') w.1) (K.projCells Γ' w.1)
        refine ⟨K.projCells Γ' w.1, ?_⟩
        have hψw : ψ w = u := ψ.apply_symm_apply u
        have h1' : K.projCells S₀' (ψ w).1 = - T (K.projCells Γ' w.1) := by
          have h1'' := h1
          rw [← hwsub] at h1''
          exact h1''
        rw [hψw] at h1'
        have huS₀ : K.projCells S₀' u.1 = - y := by
          apply Subtype.ext
          ext τ
          rw [Submodule.coe_neg, K.coe_projCells_apply]
          split_ifs with hτ
          · rfl
          · have h0 : y.1 τ = 0 :=
              Finsupp.notMem_support_iff.mp fun h ↦ hτ ((K.mem_spanCells_iff _ _).mp y.2 h)
            simp [h0]
        rw [huS₀] at h1'
        exact neg_inj.mp h1'.symm
    · intro hbij
      let TInv := LinearEquiv.ofBijective T hbij
      refine ⟨fun w₁ w₂ h ↦ ?_, fun p ↦ ?_⟩
      · rw [← sub_eq_zero]
        set w := w₁ - w₂
        have hw_eq : (w.1 : K.Chain (q + 1)) =
            (K.projCells (S \ S₀') w.1 : K.Chain (q + 1)) +
              (K.projCells Γ' w.1 : K.Chain (q + 1)) := by
          ext τ
          rw [Finsupp.coe_add, Pi.add_apply, K.coe_projCells_apply, K.coe_projCells_apply]
          by_cases hτΓ : τ ∈ Γ'
          · have hnotS : τ ∉ S \ S₀' :=
              fun h ↦ Finset.disjoint_left.mp hdisjSΓ (Finset.mem_sdiff.mp h).1 hτΓ
            simp only [hnotS, hτΓ, ↓reduceIte, zero_add]
          · by_cases hτS : τ ∈ S \ S₀'
            · simp only [hτS, hτΓ, ↓reduceIte, add_zero]
            · have h0 : (w.1 : K.Chain (q + 1)) τ = 0 :=
                Finsupp.notMem_support_iff.mp fun h ↦
                  (Finset.mem_union.mp ((K.mem_spanCells_iff _ _).mp w.2 h)).elim hτS hτΓ
              simp only [h0, hτS, hτΓ, ↓reduceIte, add_zero]
        have hwsub : w = ⟨(K.projCells (S \ S₀') w.1 : K.Chain (q + 1)) +
            (K.projCells Γ' w.1 : K.Chain (q + 1)),
            Submodule.add_mem _
              (K.spanCells_mono Finset.subset_union_left (K.projCells (S \ S₀') w.1).2)
              (K.spanCells_mono Finset.subset_union_right (K.projCells Γ' w.1).2)⟩ :=
          Subtype.ext hw_eq
        obtain ⟨h1, h2⟩ := hkey (K.projCells (S \ S₀') w.1) (K.projCells Γ' w.1)
        have hbd0 : K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P w = 0 := by
          rw [map_sub, h, sub_self]
        have hφ0 : φ (K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P w) = 0 := by
          rw [hbd0, map_zero]
        rw [hwsub] at hφ0
        have hT0 : T (K.projCells Γ' w.1) = 0 := by
          have h1' := h1
          rw [hφ0, Submodule.coe_zero, map_zero] at h1'
          exact neg_eq_zero.mp h1'.symm
        have hΓ0 : K.projCells Γ' w.1 = 0 := TInv.injective (hT0.trans (map_zero _).symm)
        have hS0 : K.projCells (S \ S₀') w.1 = 0 := by
          have h2' := h2
          have hΓ0' : (⟨(K.projCells Γ' w.1 : K.Chain (q + 1)),
              K.spanCells_mono hΓC (K.projCells Γ' w.1).2⟩ :
              K.spanCells (X.critical (q + 1))) = 0 :=
            Subtype.ext (by rw [hΓ0]; rfl)
          rw [hφ0, Submodule.coe_zero, map_zero, hΓ0', map_zero, map_zero, sub_zero] at h2'
          exact h2'.symm
        apply Subtype.ext
        rw [hw_eq, hS0, hΓ0]
        simp only [Submodule.coe_zero, add_zero]
      · set u := φ p
        let wΓ := TInv.symm (- K.projCells S₀' u.1)
        let wS := K.projCells (S \ S₀') (u.1 + X.gMap (q + 1) ⟨wΓ.1, K.spanCells_mono hΓC wΓ.2⟩)
        let w : K.spanCells ((S \ S₀') ∪ Γ') :=
          ⟨wS.1 + wΓ.1, Submodule.add_mem _
            (K.spanCells_mono Finset.subset_union_left wS.2)
            (K.spanCells_mono Finset.subset_union_right wΓ.2)⟩
        obtain ⟨h1, h2⟩ := hkey wS wΓ
        refine ⟨w, φ.injective ?_⟩
        apply Subtype.ext
        rw [sum_decomp_sdiff S₀' (φ (K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P w)),
          sum_decomp_sdiff S₀' u]
        have h1' : K.projCells S₀' (φ (K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P w)).1 =
            K.projCells S₀' u.1 := by
          dsimp [w]
          rw [h1]
          have hT : T wΓ = - K.projCells S₀' u.1 := TInv.apply_symm_apply _
          rw [hT, neg_neg]
        have h2' : K.projCells (S \ S₀') (φ (K.blockBoundaryDeg q ((S \ S₀') ∪ Γ') P w)).1 =
            K.projCells (S \ S₀') u.1 := by
          dsimp [w]
          rw [h2]
          apply Subtype.ext
          ext τ
          rw [Submodule.coe_sub, Finsupp.coe_sub, Pi.sub_apply, K.coe_projCells_apply,
            K.coe_projCells_apply, K.coe_projCells_apply]
          split_ifs with hτ
          · simp
          · simp
        rw [h1', h2']
  refine ⟨fun ⟨h0, hs⟩ q ↦ ?_, fun h ↦ ⟨hdeg0.mpr (h 0), fun q ↦ (hsucc q).mpr (h (q + 1))⟩⟩
  cases q with
  | zero => exact hdeg0.mp h0
  | succ q' => exact (hsucc q').mp (hs q')

/-- Local `W` swap operation `W_Σ^Γ X = (P, (S ∪ Γ) \ Σ, (C ∪ Σ) \ Γ)` on an HDVF `X`. -/
@[expose]
def wOp (X : HDVF K) (S₀ Γ : ∀ q, Finset (K.Cell q))
    (hS₀ : ∀ q, S₀ q ⊆ X.secondary q) (hΓ : ∀ q, Γ q ⊆ X.critical q)
    (hbij : ∀ q,
      Function.Bijective (X.wSwapMap q (S₀ q) (Γ q))) :
    HDVF K where
  primary := X.primary
  secondary q := (X.secondary q ∪ Γ q) \ S₀ q
  critical q := (X.critical q ∪ S₀ q) \ Γ q
  disjoint_ps q := by
    rw [Finset.disjoint_left]
    intro τ hP hS
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hS).1 with hS₀ | hΓ₀
    · exact Finset.disjoint_left.mp (X.disjoint_ps q) hP hS₀
    · exact Finset.disjoint_left.mp (X.disjoint_pc q) hP (hΓ q hΓ₀)
  disjoint_pc q := by
    rw [Finset.disjoint_left]
    intro τ hP hC
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hC).1 with hC₀ | hS₀m
    · exact Finset.disjoint_left.mp (X.disjoint_pc q) hP hC₀
    · exact Finset.disjoint_left.mp (X.disjoint_ps q) hP (hS₀ q hS₀m)
  disjoint_sc q := by
    rw [Finset.disjoint_left]
    intro τ hS hC
    rcases Finset.mem_sdiff.mp hS with ⟨hS₁, hnotS₀⟩
    rcases Finset.mem_sdiff.mp hC with ⟨hC₁, hnotΓ⟩
    rcases Finset.mem_union.mp hS₁ with hS₀m | hΓ₀
    · rcases Finset.mem_union.mp hC₁ with hC₀ | hS₀m'
      · exact Finset.disjoint_left.mp (X.disjoint_sc q) hS₀m hC₀
      · exact hnotS₀ hS₀m'
    · exact hnotΓ hΓ₀
  union_eq_univ q := by
    ext τ
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
    have hu : τ ∈ X.primary q ∪ X.secondary q ∪ X.critical q := by
      rw [X.union_eq_univ]
      exact Finset.mem_univ τ
    rcases Finset.mem_union.mp hu with hps | hC
    · rcases Finset.mem_union.mp hps with hP | hS
      · exact Or.inl (Or.inl hP)
      · by_cases hτS₀ : τ ∈ S₀ q
        · have hnotΓ : τ ∉ Γ q :=
            fun h ↦ Finset.disjoint_left.mp (X.disjoint_sc q) hS (hΓ q h)
          exact Or.inr ⟨Or.inr hτS₀, hnotΓ⟩
        · exact Or.inl (Or.inr ⟨Or.inl hS, hτS₀⟩)
    · by_cases hτΓ : τ ∈ Γ q
      · have hnotS₀ : τ ∉ S₀ q :=
          fun h ↦ Finset.disjoint_left.mp (X.disjoint_sc q) (hS₀ q h) hC
        exact Or.inl (Or.inr ⟨Or.inr hτΓ, hnotS₀⟩)
      · exact Or.inr ⟨Or.inl hC, hτΓ⟩
  secondary_zero := by
    have h0 := ((X.isValidW_iff S₀ Γ hS₀ hΓ).mpr hbij).1
    rw [X.secondary_zero, h0, Finset.empty_union, Finset.empty_sdiff]
  bijective_blockBoundary := ((X.isValidW_iff S₀ Γ hS₀ hΓ).mpr hbij).2

@[simp]
lemma wOp_primary (X : HDVF K) (S₀ Γ : ∀ q, Finset (K.Cell q))
    (hS₀ : ∀ q, S₀ q ⊆ X.secondary q) (hΓ : ∀ q, Γ q ⊆ X.critical q)
    (hbij : ∀ q,
      Function.Bijective (X.wSwapMap q (S₀ q) (Γ q)))
    (q : ℕ) :
    (X.wOp S₀ Γ hS₀ hΓ hbij).primary q = X.primary q := rfl

@[simp]
lemma wOp_secondary (X : HDVF K) (S₀ Γ : ∀ q, Finset (K.Cell q))
    (hS₀ : ∀ q, S₀ q ⊆ X.secondary q) (hΓ : ∀ q, Γ q ⊆ X.critical q)
    (hbij : ∀ q,
      Function.Bijective (X.wSwapMap q (S₀ q) (Γ q)))
    (q : ℕ) :
    (X.wOp S₀ Γ hS₀ hΓ hbij).secondary q = (X.secondary q ∪ Γ q) \ S₀ q := rfl

@[simp]
lemma wOp_critical (X : HDVF K) (S₀ Γ : ∀ q, Finset (K.Cell q))
    (hS₀ : ∀ q, S₀ q ⊆ X.secondary q) (hΓ : ∀ q, Γ q ⊆ X.critical q)
    (hbij : ∀ q,
      Function.Bijective (X.wSwapMap q (S₀ q) (Γ q)))
    (q : ℕ) :
    (X.wOp S₀ Γ hS₀ hΓ hbij).critical q = (X.critical q ∪ S₀ q) \ Γ q := rfl

/-- Valid `W` swap operations preserve perfection (`thm:dvf-operators` part 3). -/
theorem wOp_isPerfect (X : HDVF K) (hperf : X.IsPerfect) (S₀ Γ : ∀ q, Finset (K.Cell q))
    (hS₀ : ∀ q, S₀ q ⊆ X.secondary q) (hΓ : ∀ q, Γ q ⊆ X.critical q)
    (hbij : ∀ q,
      Function.Bijective (X.wSwapMap q (S₀ q) (Γ q))) :
    (X.wOp S₀ Γ hS₀ hΓ hbij).IsPerfect := by
  rw [HDVF.isPerfect_iff_bettiNumber_eq]
  rw [HDVF.isPerfect_iff_bettiNumber_eq] at hperf
  intro q
  rw [hperf q]
  let e := LinearEquiv.ofBijective _ (hbij q)
  have hfin : Module.finrank F (K.spanCells (Γ q)) = Module.finrank F (K.spanCells (S₀ q)) :=
    e.finrank_eq
  rw [K.finrank_spanCells, K.finrank_spanCells] at hfin
  change (X.critical q).card = ((X.critical q ∪ S₀ q) \ Γ q).card
  have hdisj : Disjoint (X.critical q) (S₀ q) :=
    Finset.disjoint_of_subset_right (hS₀ q) (X.disjoint_sc q).symm
  have hsub : Γ q ⊆ X.critical q ∪ S₀ q := Finset.Subset.trans (hΓ q) Finset.subset_union_left
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_union_of_disjoint hdisj, hfin]
  omega

/-- Validity characterization for the `M` swap operation (`thm:dvf-operators` part 2):
`M_Π^Γ X = ((P ∪ Γ) \ Π, S, (C ∪ Π) \ Γ)` is a valid HDVF iff
`j_Γ ∘ f ∘ i_Π : Span Π →ₗ[F] Span Γ` is bijective in every degree. -/
theorem isValidM_iff (X : HDVF K) (P₀ Γ : ∀ q, Finset (K.Cell q))
    (hP₀ : ∀ q, P₀ q ⊆ X.primary q) (hΓ : ∀ q, Γ q ⊆ X.critical q) :
    (∀ q, Function.Bijective
      (K.blockBoundaryDeg q (X.secondary (q + 1)) ((X.primary q ∪ Γ q) \ P₀ q))) ↔
      ∀ q, Function.Bijective (X.mSwapMap q (P₀ q) (Γ q)) := by
  have hdeg : ∀ q,
      Function.Bijective
        (K.blockBoundaryDeg q (X.secondary (q + 1)) ((X.primary q ∪ Γ q) \ P₀ q)) ↔
      Function.Bijective (X.mSwapMap q (P₀ q) (Γ q)) := by
    intro q
    set P := X.primary q
    set S := X.secondary (q + 1)
    set P₀' := P₀ q
    set Γ' := Γ q
    have hP₀P : P₀' ⊆ P := hP₀ q
    have hΓC : Γ' ⊆ X.critical q := hΓ q
    have hdisjPΓ : Disjoint P Γ' :=
      Finset.disjoint_of_subset_right hΓC (X.disjoint_pc q)
    have hdisjP₀Γ : Disjoint P₀' Γ' :=
      Finset.disjoint_of_subset_left hP₀P hdisjPΓ
    have hP'eq : (P ∪ Γ') \ P₀' = (P \ P₀') ∪ Γ' := by
      ext τ
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hnot⟩
        · exact Or.inl ⟨h1, hnot⟩
        · exact Or.inr h2
      · rintro (⟨h1, hnot⟩ | h2)
        · exact ⟨Or.inl h1, hnot⟩
        · exact ⟨Or.inr h2, fun h ↦ Finset.disjoint_left.mp hdisjP₀Γ h h2⟩
    rw [hP'eq]
    let φ := X.blockInvEquiv q
    let T : K.spanCells P₀' →ₗ[F] K.spanCells Γ' :=
      X.mSwapMap q P₀' Γ'
    have hkey : ∀ (p₀ : K.spanCells (P \ P₀')) (pP₀ : K.spanCells P₀'),
        let p : K.spanCells P := ⟨p₀.1 + pP₀.1, Submodule.add_mem _
          (K.spanCells_mono Finset.sdiff_subset p₀.2)
          (K.spanCells_mono hP₀P pP₀.2)⟩
        let v := K.blockBoundaryDeg q S ((P \ P₀') ∪ Γ') (φ p)
        K.projCells (P \ P₀') v.1 = p₀ ∧
        K.projCells Γ' v.1 =
          - K.projCells Γ' (X.fMap q p₀.1) - T pP₀ := by
      intro p₀ pP₀
      dsimp
      set p : K.spanCells P := ⟨p₀.1 + pP₀.1, Submodule.add_mem _
        (K.spanCells_mono Finset.sdiff_subset p₀.2)
        (K.spanCells_mono hP₀P pP₀.2)⟩
      have hφp : K.projCells P (K.boundaryStep q (φ p).1) = p :=
        X.blockBoundaryDeg_blockInvEquiv q p
      have hP0 : K.projCells (P \ P₀') (K.boundaryStep q (φ p).1) = p₀ := by
        apply Subtype.ext
        ext τ
        rw [K.coe_projCells_apply]
        split_ifs with hτ
        · have h := congrArg (fun u : K.spanCells P ↦ u.1 τ) hφp
          have hτP : τ ∈ P := (Finset.mem_sdiff.mp hτ).1
          simp only [K.coe_projCells_apply, hτP, ↓reduceIte] at h
          have h0 : pP₀.1 τ = 0 :=
            Finsupp.notMem_support_iff.mp fun hm ↦
              (Finset.mem_sdiff.mp hτ).2 ((K.mem_spanCells_iff _ _).mp pP₀.2 hm)
          simpa [p, h0] using h
        · exact (Finsupp.notMem_support_iff.mp fun hm ↦
            hτ ((K.mem_spanCells_iff _ _).mp p₀.2 hm)).symm
      have hΓeq : K.projCells Γ' (K.boundaryStep q (φ p).1) =
          - K.projCells Γ' (X.fMap q p₀.1) - T pP₀ := by
        have hp_eq : (p.1 : K.Chain q) = p₀.1 + pP₀.1 := rfl
        have hf_eq : (X.fMap q p.1 : K.Chain q) =
            - (K.projCells (X.critical q) (K.boundaryStep q (φ p).1) : K.Chain q) := by
          rw [X.fMap_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
          have h0 : K.projCells (X.critical q) p.1 = 0 :=
            K.projCells_eq_zero_of_disjoint (X.disjoint_pc q).symm p.2
          have hh : X.hMap q p.1 = (φ p).1 := by
            rw [X.hMap_def, LinearMap.comp_apply, LinearMap.comp_apply]
            have hpproj : K.projCells P p.1 = p := K.projCells_inclCells P p
            rw [hpproj]
            rfl
          rw [h0, hh, Submodule.coe_sub, Submodule.coe_zero, zero_sub]
        have hproj_f : K.projCells Γ' (X.fMap q p.1) =
            - K.projCells Γ' (K.boundaryStep q (φ p).1) := by
          apply Subtype.ext
          ext τ
          rw [Submodule.coe_neg, Finsupp.coe_neg, Pi.neg_apply, K.coe_projCells_apply,
            K.coe_projCells_apply]
          split_ifs with hτ
          · have h := congrArg (fun u : K.Chain q ↦ u τ) hf_eq
            simpa [K.coe_projCells_apply, hΓC hτ] using h
          · rw [neg_zero]
        have hneg : K.projCells Γ' (K.boundaryStep q (φ p).1) =
            - K.projCells Γ' (X.fMap q p.1) := by
          rw [hproj_f, neg_neg]
        rw [hneg, hp_eq, map_add, Submodule.coe_add, map_add, neg_add, ← sub_eq_add_neg]
        rfl
      refine ⟨?_, ?_⟩
      · apply Subtype.ext
        ext τ
        have h := congrArg (fun u : K.spanCells (P \ P₀') ↦ u.1 τ) hP0
        by_cases hτ : τ ∈ P \ P₀'
        · have hmem : τ ∈ (P \ P₀') ∪ Γ' := Finset.mem_union_left _ hτ
          simpa [K.coe_projCells_apply, K.coe_blockBoundaryDeg_apply, hτ, hmem] using h
        · have hlhs : (K.projCells (P \ P₀')
              (K.blockBoundaryDeg q S ((P \ P₀') ∪ Γ') (φ p)).1 : K.Chain q) τ = 0 := by
            simp [K.coe_projCells_apply, hτ]
          have hrhs : (p₀ : K.Chain q) τ = 0 :=
            Finsupp.notMem_support_iff.mp fun hm ↦ hτ ((K.mem_spanCells_iff _ _).mp p₀.2 hm)
          exact hlhs.trans hrhs.symm
      · apply Subtype.ext
        ext τ
        have h := congrArg (fun u : K.spanCells Γ' ↦ u.1 τ) hΓeq
        by_cases hτ : τ ∈ Γ'
        · have hmem : τ ∈ (P \ P₀') ∪ Γ' := Finset.mem_union_right _ hτ
          simpa [K.coe_projCells_apply, K.coe_blockBoundaryDeg_apply, hτ, hmem] using h
        · have hlhs : (K.projCells Γ'
              (K.blockBoundaryDeg q S ((P \ P₀') ∪ Γ') (φ p)).1 : K.Chain q) τ = 0 := by
            simp [K.coe_projCells_apply, hτ]
          have hrhs : ((- K.projCells Γ' (X.fMap q p₀.1) - T pP₀ : K.spanCells Γ') :
              K.Chain q) τ = 0 :=
            Finsupp.notMem_support_iff.mp fun hm ↦
              hτ ((K.mem_spanCells_iff _ _).mp (- K.projCells Γ' (X.fMap q p₀.1) - T pP₀).2 hm)
          exact hlhs.trans hrhs.symm
    constructor
    · intro hbij
      let ψ := LinearEquiv.ofBijective
        ((K.blockBoundaryDeg q S ((P \ P₀') ∪ Γ')).comp φ.toLinearMap) (hbij.comp φ.bijective)
      have hdisj : Disjoint (P \ P₀') Γ' :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset hdisjPΓ
      have hsdiff_eq : ((P \ P₀') ∪ Γ') \ Γ' = P \ P₀' :=
        Finset.union_sdiff_cancel_right hdisj
      refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
      · rw [← sub_eq_zero]
        set x := x₁ - x₂
        have hx : T x = 0 := by rw [map_sub, h, sub_self]
        let p : K.spanCells P := ⟨(0 : K.spanCells (P \ P₀')).1 + x.1, Submodule.add_mem _
          (K.spanCells_mono Finset.sdiff_subset (0 : K.spanCells (P \ P₀')).2)
          (K.spanCells_mono hP₀P x.2)⟩
        obtain ⟨h1, h2⟩ := hkey 0 x
        have hψ0 : ψ p = 0 := by
          apply Subtype.ext
          rw [sum_decomp_sdiff Γ' (ψ p), hsdiff_eq]
          have h1' : K.projCells (P \ P₀') (ψ p).1 = 0 := h1
          have h2' : K.projCells Γ' (ψ p).1 = 0 := by
            change K.projCells Γ' (K.blockBoundaryDeg q S ((P \ P₀') ∪ Γ') (φ p)).1 = 0
            rw [h2, Submodule.coe_zero, map_zero, Submodule.coe_zero, map_zero, neg_zero,
              zero_sub, hx, neg_zero]
          rw [h1', h2']
          simp only [Submodule.coe_zero, add_zero]
        have hp0 : p = 0 := ψ.injective (hψ0.trans (map_zero _).symm)
        apply Subtype.ext
        have hpval : (p : K.Chain q) = 0 := congrArg Subtype.val hp0
        simpa [p] using hpval
      · let v : K.spanCells ((P \ P₀') ∪ Γ') :=
          ⟨- y.1, Submodule.neg_mem _ (K.spanCells_mono Finset.subset_union_right y.2)⟩
        set p := ψ.symm v
        have hp_split : (p.1 : K.Chain q) =
            (K.projCells (P \ P₀') p.1 : K.Chain q) + (K.projCells P₀' p.1 : K.Chain q) :=
          sum_decomp_sdiff P₀' p
        have hpeq : (⟨(K.projCells (P \ P₀') p.1 : K.Chain q) +
            (K.projCells P₀' p.1 : K.Chain q),
            Submodule.add_mem _
              (K.spanCells_mono Finset.sdiff_subset (K.projCells (P \ P₀') p.1).2)
              (K.spanCells_mono hP₀P (K.projCells P₀' p.1).2)⟩ : K.spanCells P) = p :=
          Subtype.ext hp_split.symm
        obtain ⟨h1, h2⟩ := hkey (K.projCells (P \ P₀') p.1) (K.projCells P₀' p.1)
        have hψv : ψ p = v := ψ.apply_symm_apply v
        have hP0 : K.projCells (P \ P₀') p.1 = 0 := by
          have h1' : K.projCells (P \ P₀') (ψ p).1 = 0 := by
            rw [hψv]
            exact K.projCells_eq_zero_of_disjoint hdisj (Submodule.neg_mem _ y.2)
          have h1'' : K.projCells (P \ P₀') (ψ p).1 = K.projCells (P \ P₀') p.1 := by
            have h1₀ := h1
            rw [hpeq] at h1₀
            exact h1₀
          exact h1''.symm.trans h1'
        have h2' : K.projCells Γ' (ψ p).1 = - T (K.projCells P₀' p.1) := by
          have h2₀ := h2
          rw [hpeq, hP0, Submodule.coe_zero, map_zero, Submodule.coe_zero, map_zero, neg_zero,
            zero_sub] at h2₀
          exact h2₀
        rw [hψv] at h2'
        have hvΓ : K.projCells Γ' v.1 = - y := by
          apply Subtype.ext
          ext τ
          rw [Submodule.coe_neg, K.coe_projCells_apply]
          split_ifs with hτ
          · rfl
          · have h0 : y.1 τ = 0 :=
              Finsupp.notMem_support_iff.mp fun h ↦ hτ ((K.mem_spanCells_iff _ _).mp y.2 h)
            simp [h0]
        rw [hvΓ] at h2'
        exact ⟨K.projCells P₀' p.1, neg_inj.mp h2'.symm⟩
    · intro hbij
      let TInv := LinearEquiv.ofBijective T hbij
      have hdisj : Disjoint (P \ P₀') Γ' :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset hdisjPΓ
      have hsdiff_eq : ((P \ P₀') ∪ Γ') \ Γ' = P \ P₀' :=
        Finset.union_sdiff_cancel_right hdisj
      refine ⟨fun s₁ s₂ h ↦ ?_, fun v ↦ ?_⟩
      · rw [← sub_eq_zero]
        set p := φ.symm (s₁ - s₂)
        have hbd0 : K.blockBoundaryDeg q S ((P \ P₀') ∪ Γ') (φ p) = 0 := by
          rw [φ.apply_symm_apply, map_sub, h, sub_self]
        have hp_split := sum_decomp_sdiff P₀' p
        have hpeq : (⟨(K.projCells (P \ P₀') p.1 : K.Chain q) +
            (K.projCells P₀' p.1 : K.Chain q),
            Submodule.add_mem _
              (K.spanCells_mono Finset.sdiff_subset (K.projCells (P \ P₀') p.1).2)
              (K.spanCells_mono hP₀P (K.projCells P₀' p.1).2)⟩ : K.spanCells P) = p :=
          Subtype.ext hp_split.symm
        obtain ⟨h1, h2⟩ := hkey (K.projCells (P \ P₀') p.1) (K.projCells P₀' p.1)
        have hP0 : K.projCells (P \ P₀') p.1 = 0 := by
          have h1' := h1
          rw [hpeq, hbd0, Submodule.coe_zero, map_zero] at h1'
          exact h1'.symm
        have hT0 : T (K.projCells P₀' p.1) = 0 := by
          have h2' := h2
          rw [hpeq, hbd0, Submodule.coe_zero, map_zero, hP0, Submodule.coe_zero,
            map_zero, Submodule.coe_zero, map_zero, neg_zero, zero_sub] at h2'
          exact neg_eq_zero.mp h2'.symm
        have hP₀0 : K.projCells P₀' p.1 = 0 := TInv.injective (hT0.trans (map_zero _).symm)
        have hp0 : p = 0 := Subtype.ext (by
          rw [hp_split, hP0, hP₀0]
          simp only [Submodule.coe_zero, add_zero])
        exact φ.symm.injective (hp0.trans (map_zero _).symm)
      · let p₀ := K.projCells (P \ P₀') v.1
        let pP₀ := TInv.symm (- K.projCells Γ' v.1 - K.projCells Γ' (X.fMap q p₀.1))
        let p : K.spanCells P := ⟨p₀.1 + pP₀.1, Submodule.add_mem _
          (K.spanCells_mono Finset.sdiff_subset p₀.2)
          (K.spanCells_mono hP₀P pP₀.2)⟩
        obtain ⟨h1, h2⟩ := hkey p₀ pP₀
        refine ⟨φ p, ?_⟩
        apply Subtype.ext
        rw [sum_decomp_sdiff Γ' (K.blockBoundaryDeg q S ((P \ P₀') ∪ Γ') (φ p)),
          sum_decomp_sdiff Γ' v, hsdiff_eq]
        have h1' : K.projCells (P \ P₀')
            (K.blockBoundaryDeg q S ((P \ P₀') ∪ Γ') (φ p)).1 = p₀ := h1
        have h2' : K.projCells Γ'
            (K.blockBoundaryDeg q S ((P \ P₀') ∪ Γ') (φ p)).1 = K.projCells Γ' v.1 := by
          rw [h2]
          have hT : T pP₀ = - K.projCells Γ' v.1 - K.projCells Γ' (X.fMap q p₀.1) :=
            TInv.apply_symm_apply _
          rw [hT]
          abel
        rw [h1', h2']
  exact ⟨fun h q ↦ (hdeg q).mp (h q), fun h q ↦ (hdeg q).mpr (h q)⟩

/-- Local `M` swap operation `M_Π^Γ X = ((P ∪ Γ) \ Π, S, (C ∪ Π) \ Γ)` on an HDVF `X`. -/
@[expose]
def mOp (X : HDVF K) (P₀ Γ : ∀ q, Finset (K.Cell q))
    (hP₀ : ∀ q, P₀ q ⊆ X.primary q) (hΓ : ∀ q, Γ q ⊆ X.critical q)
    (hbij : ∀ q,
      Function.Bijective (X.mSwapMap q (P₀ q) (Γ q))) :
    HDVF K where
  primary q := (X.primary q ∪ Γ q) \ P₀ q
  secondary := X.secondary
  critical q := (X.critical q ∪ P₀ q) \ Γ q
  disjoint_ps q := by
    rw [Finset.disjoint_left]
    intro τ hP hS
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hP).1 with hP₀ | hΓ₀
    · exact Finset.disjoint_left.mp (X.disjoint_ps q) hP₀ hS
    · exact Finset.disjoint_left.mp (X.disjoint_sc q) hS (hΓ q hΓ₀)
  disjoint_pc q := by
    rw [Finset.disjoint_left]
    intro τ hP hC
    rcases Finset.mem_sdiff.mp hP with ⟨hP₁, hnotP₀⟩
    rcases Finset.mem_sdiff.mp hC with ⟨hC₁, hnotΓ⟩
    rcases Finset.mem_union.mp hP₁ with hP₀m | hΓ₀
    · rcases Finset.mem_union.mp hC₁ with hC₀ | hP₀m'
      · exact Finset.disjoint_left.mp (X.disjoint_pc q) hP₀m hC₀
      · exact hnotP₀ hP₀m'
    · exact hnotΓ hΓ₀
  disjoint_sc q := by
    rw [Finset.disjoint_left]
    intro τ hS hC
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hC).1 with hC₀ | hP₀m
    · exact Finset.disjoint_left.mp (X.disjoint_sc q) hS hC₀
    · exact Finset.disjoint_left.mp (X.disjoint_ps q) (hP₀ q hP₀m) hS
  union_eq_univ q := by
    ext τ
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
    have hu : τ ∈ X.primary q ∪ X.secondary q ∪ X.critical q := by
      rw [X.union_eq_univ]
      exact Finset.mem_univ τ
    rcases Finset.mem_union.mp hu with hps | hC
    · rcases Finset.mem_union.mp hps with hP | hS
      · by_cases hτP₀ : τ ∈ P₀ q
        · have hnotΓ : τ ∉ Γ q :=
            fun h ↦ Finset.disjoint_left.mp (X.disjoint_pc q) hP (hΓ q h)
          exact Or.inr ⟨Or.inr hτP₀, hnotΓ⟩
        · exact Or.inl (Or.inl ⟨Or.inl hP, hτP₀⟩)
      · exact Or.inl (Or.inr hS)
    · by_cases hτΓ : τ ∈ Γ q
      · have hnotP₀ : τ ∉ P₀ q :=
          fun h ↦ Finset.disjoint_left.mp (X.disjoint_pc q) (hP₀ q h) hC
        exact Or.inl (Or.inl ⟨Or.inr hτΓ, hnotP₀⟩)
      · exact Or.inr ⟨Or.inl hC, hτΓ⟩
  secondary_zero := X.secondary_zero
  bijective_blockBoundary := (X.isValidM_iff P₀ Γ hP₀ hΓ).mpr hbij

@[simp]
lemma mOp_primary (X : HDVF K) (P₀ Γ : ∀ q, Finset (K.Cell q))
    (hP₀ : ∀ q, P₀ q ⊆ X.primary q) (hΓ : ∀ q, Γ q ⊆ X.critical q)
    (hbij : ∀ q,
      Function.Bijective (X.mSwapMap q (P₀ q) (Γ q)))
    (q : ℕ) :
    (X.mOp P₀ Γ hP₀ hΓ hbij).primary q = (X.primary q ∪ Γ q) \ P₀ q := rfl

@[simp]
lemma mOp_secondary (X : HDVF K) (P₀ Γ : ∀ q, Finset (K.Cell q))
    (hP₀ : ∀ q, P₀ q ⊆ X.primary q) (hΓ : ∀ q, Γ q ⊆ X.critical q)
    (hbij : ∀ q,
      Function.Bijective (X.mSwapMap q (P₀ q) (Γ q)))
    (q : ℕ) :
    (X.mOp P₀ Γ hP₀ hΓ hbij).secondary q = X.secondary q := rfl

@[simp]
lemma mOp_critical (X : HDVF K) (P₀ Γ : ∀ q, Finset (K.Cell q))
    (hP₀ : ∀ q, P₀ q ⊆ X.primary q) (hΓ : ∀ q, Γ q ⊆ X.critical q)
    (hbij : ∀ q,
      Function.Bijective (X.mSwapMap q (P₀ q) (Γ q)))
    (q : ℕ) :
    (X.mOp P₀ Γ hP₀ hΓ hbij).critical q = (X.critical q ∪ P₀ q) \ Γ q := rfl

/-- Valid `M` swap operations preserve perfection (`thm:dvf-operators` part 3). -/
theorem mOp_isPerfect (X : HDVF K) (hperf : X.IsPerfect) (P₀ Γ : ∀ q, Finset (K.Cell q))
    (hP₀ : ∀ q, P₀ q ⊆ X.primary q) (hΓ : ∀ q, Γ q ⊆ X.critical q)
    (hbij : ∀ q,
      Function.Bijective (X.mSwapMap q (P₀ q) (Γ q))) :
    (X.mOp P₀ Γ hP₀ hΓ hbij).IsPerfect := by
  rw [HDVF.isPerfect_iff_bettiNumber_eq]
  rw [HDVF.isPerfect_iff_bettiNumber_eq] at hperf
  intro q
  rw [hperf q]
  let e := LinearEquiv.ofBijective _ (hbij q)
  have hfin : Module.finrank F (K.spanCells (P₀ q)) = Module.finrank F (K.spanCells (Γ q)) :=
    e.finrank_eq
  rw [K.finrank_spanCells, K.finrank_spanCells] at hfin
  change (X.critical q).card = ((X.critical q ∪ P₀ q) \ Γ q).card
  have hdisj : Disjoint (X.critical q) (P₀ q) :=
    Finset.disjoint_of_subset_right (hP₀ q) (X.disjoint_pc q).symm
  have hsub : Γ q ⊆ X.critical q ∪ P₀ q := Finset.Subset.trans (hΓ q) Finset.subset_union_left
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_union_of_disjoint hdisj, hfin]
  omega

end HDVF

end CellularComplex

end PaperLib.AlgebraicTopology
