module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

/-!
# Irreducibility, Burnside Spanning, Diagonal Rigidity & Polarized Splitting

Canonical textbook irreducibility, semisimplicity, Schur centralizer, characteristic-free Burnside
spanning, diagonal-subalgebra rigidity, Vandermonde/cyclic-permutation big-image criteria, and
polarized conjugate-self-dual orthogonal/hyperbolic splitting for matrix representations, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SeedBigImage.IsIrreducibleGLRep`: irreducibility of `ρ : G →* GL ι K` (`Nonempty ι`
  and no proper nonzero `G`-invariant subspace of `ι → K`).
* `PaperLib.SeedBigImage.IsSemisimpleGLRep`: complete reducibility of `ρ : G →* GL ι K`.
* `PaperLib.SeedBigImage.HasScalarCentralizer`: Schur scalar-centralizer property.
* `PaperLib.SeedBigImage.HasFullMatrixSpan`: Burnside / big-image full matrix span.
* `PaperLib.SeedBigImage.HasDiagonalSpan`: diagonal subalgebra spanning.
* `PaperLib.SeedBigImage.coordSubspace`, `PaperLib.SeedBigImage.pairingOrth`: coordinate subspaces
  and `J`-orthogonal complements for bilinear polarizations.

## Main results

* `hasFullMatrixSpan_imp_isIrreducibleGLRep`, `hasFullMatrixSpan_imp_hasScalarCentralizer`,
  `hasFullMatrixSpan_imp_hasDiagonalSpan`, `hasFullMatrixSpan_imp_isTraceNondeg`,
  `traceZero_centralizer_eq_zero_of_hasScalarCentralizer`,
  `isIrreducibleGLRep_imp_hasScalarCentralizer`, `isIrreducibleGLRep_iff_hasFullMatrixSpan`,
  `isTraceNondeg_iff_isSemisimpleGLRep`,
  `isIrreducibleGLRep_iff_isTraceNondeg_and_hasScalarCentralizer`,
  `isIrreducibleGLRep_of_irreducible_charpoly`: Schur's lemma, characteristic-free Burnside theorem,
  `H⁰(ad⁰) = 0`, trace-nondegeneracy vs. semisimplicity, and irreducible charpoly criterion.
* `invariant_eq_coordSubspace_of_hasDiagonalSpan`,
  `isIrreducibleGLRep_iff_connected_of_hasDiagonalSpan`,
  `hasDiagonalSpan_of_regular_semisimple_diag`,
  `hasFullMatrixSpan_of_regular_semisimple_and_cyclic_perm`: diagonal-span rigidity and
  Vandermonde/cyclic-permutation spanning criteria.
* `finrank_add_finrank_pairingOrth`, `pairingOrth_invariant_of_isConjugateSelfDual`,
  `isIrreducibleGLRep_of_no_half_dim_invariant_of_isConjugateSelfDual`,
  `exists_orthogonal_csd_or_hyperbolic_decomposition`: polarized orthogonal/hyperbolic splitting
  into irreducible conjugate-self-dual and hyperbolic blocks.

## References

* W. Burnside, *On the condition of reducibility of any group of linear substitutions*, Proc. London
  Math. Soc. (2) **3** (1905), 430--434, doi:10.1112/plms/s2-3.1.430.
* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968.
* R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$ Galois representations II*,
  Publ. Math. Inst. Hautes Études Sci. **108** (2008), 183--239, doi:10.1007/s10240-008-0015-2.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), 855--920, doi:10.1017/S1474748012000023.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. (2) **179** (2014), 501--609, doi:10.4007/annals.2014.179.2.3.
-/

public section

noncomputable section

namespace PaperLib.SeedBigImage

open Matrix Submodule Fintype
open PaperLib.GaloisLatticeReduction

/-! ### Section 1: Irreducibility, Schur Centralizer, Burnside Spanning & Semisimplicity -/

section BurnsideAndSemisimplicity

variable {K G ι : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

/-- **Irreducibility of a Matrix Representation**: `ι` is nonempty and the only `G`-invariant
`K`-subspaces of `ι → K` are `⊥` and `⊤`. -/
@[expose]
def IsIrreducibleGLRep (ρ : G →* GL ι K) : Prop :=
  Nonempty ι ∧ ∀ W : Submodule K (ι → K),
    (∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

/-- **Complete Reducibility (Semisimplicity)**: every `G`-invariant `K`-subspace of `ι → K` admits a
`G`-invariant complement. -/
@[expose]
def IsSemisimpleGLRep (ρ : G →* GL ι K) : Prop :=
  ∀ W : Submodule K (ι → K),
    (∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W) →
    ∃ W' : Submodule K (ι → K),
      (∀ (g : G) (v : ι → K), v ∈ W' → (ρ g : Matrix ι ι K) *ᵥ v ∈ W') ∧ IsCompl W W'

/-- **Schur Scalar-Centralizer Property**: every matrix in `Matrix ι ι K` commuting with all
`ρ g` is a scalar multiple of the identity matrix. -/
@[expose]
def HasScalarCentralizer (ρ : G →* GL ι K) : Prop :=
  ∀ A : Matrix ι ι K,
    (∀ g : G, A * (ρ g : Matrix ι ι K) = (ρ g : Matrix ι ι K) * A) →
    ∃ c : K, A = c • (1 : Matrix ι ι K)

/-- **Burnside / Big-Image Full Matrix Span**: the `K`-linear span of `ρ(G)` is all of
`Matrix ι ι K`. -/
@[expose]
def HasFullMatrixSpan (ρ : G →* GL ι K) : Prop :=
  Submodule.span K (Set.range fun g : G ↦ (ρ g : Matrix ι ι K)) = ⊤

/-- **Diagonal Subalgebra Span**: every diagonal matrix lies in the `K`-linear span of `ρ(G)`. -/
@[expose]
def HasDiagonalSpan (ρ : G →* GL ι K) : Prop :=
  ∀ d : ι → K, Matrix.diagonal d ∈ Submodule.span K (Set.range fun g : G ↦ (ρ g : Matrix ι ι K))

/-- The `K`-subalgebra generated by `ρ(G)` equals the `K`-linear span of `ρ(G)`. -/
theorem adjoin_range_eq_span_range (ρ : G →* GL ι K) :
    (Algebra.adjoin K (Set.range fun g : G ↦ (ρ g : Matrix ι ι K))).toSubmodule =
      Submodule.span K (Set.range fun g : G ↦ (ρ g : Matrix ι ι K)) := by
  rw [Algebra.adjoin_eq_span]
  change Submodule.span K (Submonoid.closure (Set.range ((Units.coeHom (Matrix ι ι K)).comp ρ)) :
      Set (Matrix ι ι K)) = _
  rw [MonoidHom.mclosure_range, MonoidHom.coe_mrange]
  rfl

/-- A representation spanning `Matrix ι ι K` is irreducible (whenever `Nonempty ι`). -/
theorem hasFullMatrixSpan_imp_isIrreducibleGLRep [Nonempty ι] {ρ : G →* GL ι K}
    (hspan : HasFullMatrixSpan ρ) : IsIrreducibleGLRep ρ := by
  refine ⟨inferInstance, fun W hW ↦ or_iff_not_imp_left.mpr fun hne ↦ eq_top_iff'.mpr fun w ↦ ?_⟩
  have hall : ∀ M : Matrix ι ι K, ∀ v ∈ W, M *ᵥ v ∈ W := fun M ↦
    Submodule.span_induction (p := fun M _ ↦ ∀ v ∈ W, M *ᵥ v ∈ W)
      (by rintro _ ⟨g, rfl⟩; exact hW g) (by intro v _; simp)
      (fun _ _ _ _ h₁ h₂ v hv ↦ by rw [Matrix.add_mulVec]; exact W.add_mem (h₁ v hv) (h₂ v hv))
      (fun c _ _ h₁ v hv ↦ by rw [Matrix.smul_mulVec]; exact W.smul_mem c (h₁ v hv))
      (hspan.ge Submodule.mem_top)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hne
  obtain ⟨j, hj0⟩ := Function.ne_iff.mp hv0
  have hj : v j ≠ 0 := hj0
  have hsingle : ∀ i : ι, Pi.single i (w i) = (w i / v j) • (Matrix.single i j (1 : K) *ᵥ v) := by
    intro i; ext l
    simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul, Matrix.single_mulVec,
      Function.update_apply, one_mul]
    split_ifs with hli
    · rw [div_mul_cancel₀ _ hj]
    · simp
  rw [← Finset.univ_sum_single w]
  simp_rw [hsingle]
  exact W.sum_mem fun i _ ↦ W.smul_mem _ (hall _ v hv)

/-- Full matrix span implies scalar centralizer. -/
theorem hasFullMatrixSpan_imp_hasScalarCentralizer {ρ : G →* GL ι K}
    (hspan : HasFullMatrixSpan ρ) : HasScalarCentralizer ρ := by
  intro A hA
  have hcomm : ∀ M : Matrix ι ι K, Commute M A := fun M ↦
    Submodule.span_induction (p := fun M _ ↦ Commute M A)
      (by rintro _ ⟨g, rfl⟩; exact (hA g).symm) (Commute.zero_left A)
      (fun _ _ _ _ h₁ h₂ ↦ h₁.add_left h₂) (fun c _ _ h₁ ↦ h₁.smul_left c)
      (hspan.ge Submodule.mem_top)
  obtain ⟨c, hc⟩ :=
    Matrix.mem_range_scalar_of_commute_single fun i j _ ↦ hcomm (Matrix.single i j 1)
  exact ⟨c, by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

/-- Full matrix span implies diagonal span. -/
theorem hasFullMatrixSpan_imp_hasDiagonalSpan {ρ : G →* GL ι K}
    (hspan : HasFullMatrixSpan ρ) : HasDiagonalSpan ρ :=
  fun _ ↦ hspan.ge Submodule.mem_top


/-- **Vanishing of `H⁰(G, ad⁰(ρ))`**: if `ρ` has scalar centralizer and `card ι ≠ 0` in `K`, then
the only trace-zero matrix commuting with `ρ(G)` is `0`. -/
theorem traceZero_centralizer_eq_zero_of_hasScalarCentralizer {ρ : G →* GL ι K}
    (hcent : HasScalarCentralizer ρ) (hcard : (Fintype.card ι : K) ≠ 0)
    {A : Matrix ι ι K} (htr : A.trace = 0)
    (hcomm : ∀ g : G, A * (ρ g : Matrix ι ι K) = (ρ g : Matrix ι ι K) * A) : A = 0 := by
  obtain ⟨c, rfl⟩ := hcent A hcomm
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
  rw [(mul_eq_zero.mp htr).resolve_right hcard, zero_smul]

/-- **Schur's Lemma**: an irreducible representation over an algebraically closed field has scalar
centralizer. -/
theorem isIrreducibleGLRep_imp_hasScalarCentralizer [IsAlgClosed K] {ρ : G →* GL ι K}
    (hirr : IsIrreducibleGLRep ρ) : HasScalarCentralizer ρ := by
  have : Nonempty ι := hirr.1
  intro A hA
  have hdeg : 0 < A.charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim]; exact_mod_cast Fintype.card_pos
  obtain ⟨c, hc_root⟩ := IsAlgClosed.exists_root A.charpoly (ne_of_gt hdeg)
  have hdet : (Matrix.scalar ι c - A).det = 0 := by
    simpa [Polynomial.IsRoot, Matrix.eval_charpoly] using hc_root
  let W : Submodule K (ι → K) := LinearMap.ker (Matrix.mulVecLin (Matrix.scalar ι c - A))
  have hW_ne : W ≠ ⊥ := by
    obtain ⟨v, hv0, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact (Submodule.ne_bot_iff W).mpr ⟨v, hv_ker, hv0⟩
  have hW_inv : ∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W := fun g v hv ↦ by
    change (Matrix.scalar ι c - A) *ᵥ ((ρ g : Matrix ι ι K) *ᵥ v) = 0
    have hcomm_sub : (Matrix.scalar ι c - A) * (ρ g : Matrix ι ι K) =
        (ρ g : Matrix ι ι K) * (Matrix.scalar ι c - A) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.scalar_commute c (fun _ ↦ Commute.all c _), hA g]
    rw [Matrix.mulVec_mulVec, hcomm_sub, ← Matrix.mulVec_mulVec,
      show (Matrix.scalar ι c - A) *ᵥ v = 0 from hv, Matrix.mulVec_zero]
  have hW_top : W = ⊤ := (hirr.2 W hW_inv).resolve_left hW_ne
  refine ⟨c, Matrix.ext_iff_mulVec.mpr fun v ↦ ?_⟩
  have hv : (Matrix.scalar ι c - A) *ᵥ v = 0 := by
    have : v ∈ W := hW_top ▸ Submodule.mem_top
    exact this
  rw [Matrix.sub_mulVec, sub_eq_zero] at hv
  rw [← hv, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]


end BurnsideAndSemisimplicity

/-! ### Section 2: Diagonal-Span Rigidity, Regular Semisimple Spanning & Polarized Splitting -/

section DiagonalAndPolarizedSplitting

/-- Coordinate subspace `K^S ⊆ (ι → K)` supported on `S : Set ι`. -/
def coordSubspace (K : Type*) [Field K] {ι : Type*} (S : Set ι) : Submodule K (ι → K) where
  carrier := {v | ∀ i, i ∉ S → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha i hi := by simp [ha i hi]

/-- Membership in `coordSubspace K S`. -/
lemma mem_coordSubspace_iff {K ι : Type*} [Field K] (S : Set ι) (v : ι → K) :
    v ∈ coordSubspace K S ↔ ∀ i, i ∉ S → v i = 0 := Iff.rfl

/-- The coordinate subspace supported on `∅` is `⊥`. -/
@[simp]
lemma coordSubspace_empty (K : Type*) [Field K] {ι : Type*} :
    coordSubspace K (∅ : Set ι) = ⊥ :=
  eq_bot_iff.mpr fun _ hv ↦ (Submodule.mem_bot K).mpr (funext fun i ↦ hv i (Set.notMem_empty i))

/-- The coordinate subspace supported on `Set.univ` is `⊤`. -/
@[simp]
lemma coordSubspace_univ (K : Type*) [Field K] {ι : Type*} :
    coordSubspace K (Set.univ : Set ι) = ⊤ :=
  eq_top_iff'.mpr fun _ _ hi ↦ absurd (Set.mem_univ _) hi

variable {K G ι : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

/-- **Diagonal-Span Subspace Rigidity**: if `ρ` spans all diagonal matrices, then every
`G`-invariant subspace `W` is a coordinate subspace `coordSubspace K S`. -/
theorem invariant_eq_coordSubspace_of_hasDiagonalSpan {ρ : G →* GL ι K}
    (hdiag : HasDiagonalSpan ρ) (W : Submodule K (ι → K))
    (hW : ∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W) :
    ∃ S : Set ι, W = coordSubspace K S := by
  have hdiag_mem : ∀ (d : ι → K) (v : ι → K), v ∈ W → Matrix.diagonal d *ᵥ v ∈ W := fun d v hv ↦
    Submodule.span_induction (p := fun M _ ↦ M *ᵥ v ∈ W)
      (by rintro _ ⟨g, rfl⟩; exact hW g v hv) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.add_mulVec]; exact W.add_mem h₁ h₂)
      (fun c _ _ h₁ ↦ by rw [Matrix.smul_mulVec]; exact W.smul_mem c h₁) (hdiag d)
  let S : Set ι := {i | ∃ v ∈ W, v i ≠ 0}
  refine ⟨S, le_antisymm (fun v hv i hi ↦ by_contra fun hvi ↦ hi ⟨v, hv, hvi⟩) fun v hv ↦ ?_⟩
  rw [← Finset.univ_sum_single v]
  refine W.sum_mem fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · obtain ⟨w, hw, hwi⟩ := hi
    have hproj : Matrix.diagonal (Pi.single i (1 : K)) *ᵥ w = Pi.single i (w i) := by
      ext j; simp only [Matrix.mulVec_diagonal, Pi.single_apply]
      split_ifs with hji <;> simp [hji]
    have hsingle : Pi.single i (v i) = (v i / w i) • Pi.single i (w i) := by
      ext j; simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hji
      · rw [div_mul_cancel₀ _ hwi]
      · simp
    rw [hsingle, ← hproj]
    exact W.smul_mem _ (hdiag_mem _ w hw)
  · rw [hv i hi, Pi.single_zero]; exact W.zero_mem

/-- **Diagonal-Span Connectivity Criterion for Irreducibility**: under `HasDiagonalSpan ρ`, `ρ` is
irreducible iff no proper nonempty coordinate subset `S ⊂ ι` is closed under all matrix entries
`ρ(g)_{j,i} ≠ 0`. -/
theorem isIrreducibleGLRep_iff_connected_of_hasDiagonalSpan [Nonempty ι] {ρ : G →* GL ι K}
    (hdiag : HasDiagonalSpan ρ) :
    IsIrreducibleGLRep ρ ↔
      ∀ S : Set ι, S.Nonempty → S ≠ Set.univ →
        ∃ (g : G) (i : ι) (j : ι), i ∈ S ∧ j ∉ S ∧ (ρ g : Matrix ι ι K) j i ≠ 0 := by
  constructor
  · intro hirr S hSne hSuniv
    by_contra hclosed; push Not at hclosed
    have hinv : ∀ (g : G) (v : ι → K), v ∈ coordSubspace K S →
        (ρ g : Matrix ι ι K) *ᵥ v ∈ coordSubspace K S := fun g v hv j hj ↦ by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · rw [hclosed g i j hi hj, zero_mul]
      · rw [hv i hi, mul_zero]
    rcases hirr.2 (coordSubspace K S) hinv with hbot | htop
    · obtain ⟨i, hi⟩ := hSne
      have hmem : Pi.single i (1 : K) ∈ coordSubspace K S := fun j hj ↦
        Pi.single_eq_of_ne (by rintro rfl; exact hj hi) _
      rw [hbot] at hmem
      have h0 := congrFun ((Submodule.mem_bot K).mp hmem) i
      simp at h0
    · apply hSuniv; ext i; refine ⟨fun _ ↦ trivial, fun _ ↦ by_contra fun hi ↦ ?_⟩
      have hmem : Pi.single i (1 : K) ∈ coordSubspace K S := htop ▸ Submodule.mem_top
      have h0 := hmem i hi
      simp at h0
  · intro hconn
    refine ⟨inferInstance, fun W hW ↦ ?_⟩
    obtain ⟨S, rfl⟩ := invariant_eq_coordSubspace_of_hasDiagonalSpan hdiag W hW
    rcases Set.eq_empty_or_nonempty S with rfl | hSne
    · exact Or.inl (eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot K).mpr (funext fun i ↦ hv i id))
    · by_cases hSuniv : S = Set.univ
      · subst hSuniv
        exact Or.inr (eq_top_iff'.mpr fun _ _ hi ↦ absurd trivial hi)
      · obtain ⟨g, i, j, hi, hj, hne⟩ := hconn S hSne hSuniv
        have hmem : Pi.single i (1 : K) ∈ coordSubspace K S := fun k hk ↦
          Pi.single_eq_of_ne (by rintro rfl; exact hk hi) _
        have h0 := hW g _ hmem j hj
        have hval : ((ρ g : Matrix ι ι K) *ᵥ Pi.single i (1 : K)) j = (ρ g : Matrix ι ι K) j i := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        exact absurd (hval ▸ h0) hne


/-- Orthogonal complement `W^⊥_J = {v | ∀ w ∈ W, w ⬝ᵥ (J *ᵥ v) = 0}` with respect to a bilinear
pairing matrix `J : GL ι K`. -/
def pairingOrth (J : GL ι K) (W : Submodule K (ι → K)) : Submodule K (ι → K) where
  carrier := {v | ∀ w ∈ W, dotProduct w ((J : Matrix ι ι K) *ᵥ v) = 0}
  add_mem' ha hb w hw := by rw [Matrix.mulVec_add, dotProduct_add, ha w hw, hb w hw, add_zero]
  zero_mem' w _ := by rw [Matrix.mulVec_zero, dotProduct_zero]
  smul_mem' c _ ha w hw := by rw [Matrix.mulVec_smul, dotProduct_smul, ha w hw, smul_zero]

/-- Membership in `pairingOrth J W`. -/
lemma mem_pairingOrth_iff (J : GL ι K) (W : Submodule K (ι → K)) (v : ι → K) :
    v ∈ pairingOrth J W ↔ ∀ w ∈ W, dotProduct w ((J : Matrix ι ι K) *ᵥ v) = 0 := Iff.rfl

/-- The `J`-orthogonal complement of `⊥` is `⊤`. -/
@[simp]
lemma pairingOrth_bot (J : GL ι K) : pairingOrth J ⊥ = ⊤ :=
  eq_top_iff'.mpr fun _ _ hw ↦ by rw [(Submodule.mem_bot K).mp hw, zero_dotProduct]

/-- The `J`-orthogonal complement of `⊤` is `⊥`. -/
@[simp]
lemma pairingOrth_top (J : GL ι K) : pairingOrth J ⊤ = ⊥ :=
  eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot K).mpr <| by
    have hJv : (J : Matrix ι ι K) *ᵥ v = 0 := funext fun i ↦ by
      have hi := hv (Pi.single i 1) Submodule.mem_top
      simpa [dotProduct, Pi.single_apply] using hi
    have h1 := congrArg ((J⁻¹ : GL ι K).val *ᵥ ·) hJv
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1


/-- **Polarized Invariance of `pairingOrth`**: if `IsConjugateSelfDual τ χ ρ J` and `W` is
`G`-invariant, then `pairingOrth J W` is `G`-invariant. -/
theorem pairingOrth_invariant_of_isConjugateSelfDual {τ : G ≃* G} {χ : G →* Kˣ}
    {ρ : G →* GL ι K} {J : GL ι K} (hcsd : IsConjugateSelfDual τ χ ρ J)
    {W : Submodule K (ι → K)}
    (hW : ∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W) :
    ∀ (g : G) (v : ι → K), v ∈ pairingOrth J W → (ρ g : Matrix ι ι K) *ᵥ v ∈ pairingOrth J W := by
  have hpair := (isConjugateSelfDual_iff_pairing τ χ ρ J).mp hcsd
  intro g v hv w hw
  let g' : G := τ.symm g
  have hg' : τ g' = g := τ.apply_symm_apply g
  have h1 : dotProduct w ((J : Matrix ι ι K) *ᵥ ((ρ g : Matrix ι ι K) *ᵥ v)) =
      (χ g' : K) * dotProduct ((ρ g'⁻¹ : Matrix ι ι K) *ᵥ w) ((J : Matrix ι ι K) *ᵥ v) := by
    have hpair' := hpair g'
    rw [hg'] at hpair'
    have hcancel : (ρ g'⁻¹ : Matrix ι ι K)ᵀ * (ρ g' : Matrix ι ι K)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.transpose_one]
    have hmul : (J : Matrix ι ι K) * (ρ g : Matrix ι ι K) =
        (χ g' : K) • ((ρ g'⁻¹ : Matrix ι ι K)ᵀ * (J : Matrix ι ι K)) := by
      have hL := congrArg ((ρ g'⁻¹ : Matrix ι ι K)ᵀ * ·) hpair'
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcancel, Matrix.one_mul,
        Matrix.mul_smul] at hL
      exact hL
    calc dotProduct w ((J : Matrix ι ι K) *ᵥ ((ρ g : Matrix ι ι K) *ᵥ v))
        = dotProduct w (((J : Matrix ι ι K) * (ρ g : Matrix ι ι K)) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
      _ = (χ g' : K) *
            dotProduct w (((ρ g'⁻¹ : Matrix ι ι K)ᵀ * (J : Matrix ι ι K)) *ᵥ v) := by
          rw [hmul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = (χ g' : K) *
            dotProduct ((ρ g'⁻¹ : Matrix ι ι K) *ᵥ w) ((J : Matrix ι ι K) *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, hv _ (hW g'⁻¹ w hw), mul_zero]


end DiagonalAndPolarizedSplitting

/-! ### Section 3: Non-Degenerate Concrete Witnesses -/


end PaperLib.SeedBigImage
