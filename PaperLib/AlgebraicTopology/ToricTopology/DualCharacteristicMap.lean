module

public import PaperLib.AlgebraicTopology.ToricTopology.CharacteristicMap
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import PaperLib.Combinatorics.Matroid.Representable
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Dual Characteristic Maps, Binary Matroid Gale Duality, Colorability, and Optimal Partitions

Integral toric and mod-$2$ colorability, Davis--Januszkiewicz (D--J) equivalence and standard form,
linear Gale duality between $[I_n \mid M]$ and $[M ; I_p]$, the $\mathfrak{S}_n \times
\mathfrak{S}_p$-action on injective dual characteristic matrices (IDCM), join/link/wedge
characteristic maps, and D--J-invariant optimal / weakly optimal partitions.

## Main declarations
- `LinearMap.modTwoReduction`, `LinearMap.IsDJEquiv`, `LinearMap.exists_isDJEquiv_std_on_face`,
  `PreAbstractSimplicialComplex.IsToricColorable`, `PreAbstractSimplicialComplex.IsMod2Colorable`,
  `isToricColorable_map_equiv_iff`, `isMod2Colorable_map_equiv_iff`.
- `Matrix.stdCharMatrix`, `Matrix.stdCharMap`, `Matrix.dualCharMatrix`, `Matrix.charBinaryMatroid`,
  `Matrix.dualBinaryMatroid`, `Matrix.dual_charBinaryMatroid_eq`,
  `Matrix.dual_dualBinaryMatroid_eq`, `isUnimodularlySplit_stdCharMap_iff_indep_dual`,
  `Matrix.linearIndependent_stdCharMatrix_iff_dualCharMatrix_compl`.
- `Matrix.IsIDCMMatrix`, `Matrix.IsNonzeroIDCMMatrix`, `Matrix.idcmPermAct`,
  `Matrix.charBinaryMatroidIdcmPermActIso`, `Matrix.charBinaryMatroid_idcmPermAct_iso`.
- `LinearMap.sumCharMap`, `IsUnimodularlySplit.join`, `LinearMap.linkProjCharMap`,
  `IsToricColorable.link_singleton`, `LinearMap.wedgeCharMap`, `LinearMap.canonicalWedgeCharMap`,
  `IsUnimodularlySplit.wedgeFace`, `IsUnimodularlySplit.canonicalWedgeFace`.
- `PreAbstractSimplicialComplex.IsOptimalPartition`, `IsWeaklyOptimalPartition`,
  `LinearMap.IsDJEquiv.isOptimalPartition_iff`, `LinearMap.IsDJEquiv.isWeaklyOptimalPartition_iff`.
-/

@[expose] public section

/-! ### 1. Toric Colorability, Mod-2 Reduction, and Davis–Januszkiewicz Equivalence -/

namespace LinearMap
section ModTwoReduction
variable {ι κ μ : Type*}

/-- Mod-$2$ reduction of `Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)` via `Int.castRingHom (ZMod 2)`. -/
noncomputable def modTwoReduction [Fintype ι] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2) where
  toFun u j := ∑ i : ι, Int.castRingHom (ZMod 2) (Λ (Pi.classicalSingle i 1) j) * u i
  map_add' _ _ := by ext j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Definitional unfolding of `LinearMap.modTwoReduction` on coordinates. -/
lemma modTwoReduction_def [Fintype ι] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (u : ι → ZMod 2) (j : κ) :
    Λ.modTwoReduction u j =
      ∑ i : ι, Int.castRingHom (ZMod 2) (Λ (Pi.classicalSingle i 1) j) * u i := rfl

/-- Evaluating `Λ.modTwoReduction` on a standard basis vector reduces `Λ (e_i)` modulo `2`. -/
@[simp, grind =] theorem modTwoReduction_classicalSingle [Fintype ι] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (i : ι) (j : κ) : Λ.modTwoReduction (Pi.classicalSingle i 1) j =
      Int.castRingHom (ZMod 2) (Λ (Pi.classicalSingle i 1) j) := by
  rw [modTwoReduction_def, Finset.sum_eq_single i] <;> simp_all

/-- Mod-$2$ reduction of the identity map on `ι → ℤ` is the identity map on `ι → ZMod 2`. -/
@[simp] theorem modTwoReduction_id [Fintype ι] :
    (LinearMap.id : (ι → ℤ) →ₗ[ℤ] (ι → ℤ)).modTwoReduction = LinearMap.id :=
  LinearMap.ext fun _ ↦ funext fun j ↦ by
    rw [modTwoReduction_def, LinearMap.id_apply, Finset.sum_eq_single j] <;> simp_all [eq_comm]

/-- Functoriality of `LinearMap.modTwoReduction` under composition. -/
theorem modTwoReduction_comp [Fintype ι] [Fintype κ]
    (A : (κ → ℤ) →ₗ[ℤ] (μ → ℤ)) (B : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    (A.comp B).modTwoReduction = A.modTwoReduction.comp B.modTwoReduction :=
  LinearMap.ext fun u ↦ funext fun m ↦ by
    have hAB (i : ι) : Int.castRingHom (ZMod 2) ((A.comp B) (Pi.classicalSingle i 1) m) =
        ∑ k : κ, Int.castRingHom (ZMod 2) (A (Pi.classicalSingle k 1) m) *
          Int.castRingHom (ZMod 2) (B (Pi.classicalSingle i 1) k) := by
      rw [LinearMap.comp_apply]
      conv_lhs => rw [Pi.eq_sum_classicalSingle (B (Pi.classicalSingle i 1)), map_sum]
      rw [Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]
    rw [modTwoReduction_def, LinearMap.comp_apply, modTwoReduction_def]
    simp_rw [hAB, Finset.sum_mul, modTwoReduction_def, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Mod-$2$ reduction commutes with restricting a linear map to a finite face `σ`. -/
theorem modTwoReduction_faceRestrict [Fintype ι] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (σ : Finset ι) :
    (Λ.faceRestrict σ).modTwoReduction = Λ.modTwoReduction.faceRestrict σ :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by
    rw [modTwoReduction_def, faceRestrict_apply_eq_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [faceRestrict_classicalSingle, Pi.smul_apply, smul_eq_mul,
        modTwoReduction_classicalSingle, mul_comm]

/-- Unimodular splitting of `Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)` descends to `Λ.modTwoReduction`. -/
theorem IsUnimodularlySplit.modTwoReduction [Fintype ι] [Finite κ]
    {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)} {F : LowerSet (Set ι)} (hΛ : Λ.IsUnimodularlySplit F) :
    Λ.modTwoReduction.IsUnimodularlySplit F := by
  cases nonempty_fintype κ; intro σ hσ; obtain ⟨r, hr⟩ := hΛ σ hσ
  exact ⟨r.modTwoReduction, by rw [← modTwoReduction_faceRestrict, ← modTwoReduction_comp, hr,
    modTwoReduction_id]⟩
end ModTwoReduction

section DJEquiv
variable {ι κ R : Type*} [Semiring R]

/-- Davis--Januszkiewicz (D--J) equivalence: `Λ₁, Λ₂` differ by an automorphism of `R^κ`. -/
def IsDJEquiv (Λ₁ Λ₂ : (ι → R) →ₗ[R] (κ → R)) : Prop :=
  ∃ e : (κ → R) ≃ₗ[R] (κ → R), e.toLinearMap.comp Λ₁ = Λ₂

/-- Definitional unfolding of `LinearMap.IsDJEquiv`. -/
lemma isDJEquiv_def (Λ₁ Λ₂ : (ι → R) →ₗ[R] (κ → R)) :
    Λ₁.IsDJEquiv Λ₂ = ∃ e : (κ → R) ≃ₗ[R] (κ → R), e.toLinearMap.comp Λ₁ = Λ₂ := rfl

/-- Characterization of `LinearMap.IsDJEquiv` via a codomain linear automorphism. -/
@[grind =] theorem isDJEquiv_iff {Λ₁ Λ₂ : (ι → R) →ₗ[R] (κ → R)} :
    Λ₁.IsDJEquiv Λ₂ ↔ ∃ e : (κ → R) ≃ₗ[R] (κ → R), e.toLinearMap.comp Λ₁ = Λ₂ := Iff.rfl

/-- Reflexivity of Davis--Januszkiewicz equivalence. -/
theorem IsDJEquiv.refl (Λ : (ι → R) →ₗ[R] (κ → R)) : Λ.IsDJEquiv Λ :=
  ⟨LinearEquiv.refl R (κ → R), LinearMap.id_comp Λ⟩

/-- Symmetry of Davis--Januszkiewicz equivalence. -/
theorem IsDJEquiv.symm {Λ₁ Λ₂ : (ι → R) →ₗ[R] (κ → R)} (h : Λ₁.IsDJEquiv Λ₂) :
    Λ₂.IsDJEquiv Λ₁ := let ⟨e, he⟩ := h; ⟨e.symm, LinearMap.ext fun _ ↦ by simp [← he]⟩

/-- Transitivity of Davis--Januszkiewicz equivalence. -/
theorem IsDJEquiv.trans {Λ₁ Λ₂ Λ₃ : (ι → R) →ₗ[R] (κ → R)}
    (h₁₂ : Λ₁.IsDJEquiv Λ₂) (h₂₃ : Λ₂.IsDJEquiv Λ₃) : Λ₁.IsDJEquiv Λ₃ :=
  let ⟨e₁, h₁⟩ := h₁₂; let ⟨e₂, h₂⟩ := h₂₃
  ⟨e₁.trans e₂, LinearMap.ext fun _ ↦ by simp [← h₂, ← h₁]⟩

/-- Davis--Januszkiewicz equivalence is an equivalence relation on `(ι → R) →ₗ[R] (κ → R)`. -/
theorem equivalence_isDJEquiv : Equivalence (IsDJEquiv (ι := ι) (κ := κ) (R := R)) :=
  ⟨IsDJEquiv.refl, IsDJEquiv.symm, IsDJEquiv.trans⟩

/-- D--J equivalent maps have the same unimodular splitting property on any lower set `F`. -/
theorem IsDJEquiv.isUnimodularlySplit_iff {Λ₁ Λ₂ : (ι → R) →ₗ[R] (κ → R)}
    (h : Λ₁.IsDJEquiv Λ₂) (F : LowerSet (Set ι)) :
    Λ₁.IsUnimodularlySplit F ↔ Λ₂.IsUnimodularlySplit F :=
  let ⟨e, he⟩ := h; he ▸ (isUnimodularlySplit_comp_equiv_iff e Λ₁ F).symm
end DJEquiv

/-- *Standard form on a face*: a map with a left inverse on `σ` (`e : σ ≃ κ`) is D--J equivalent
to one sending `σ` to the standard basis of `κ → R`. -/
theorem exists_isDJEquiv_std_on_face {ι κ R : Type*} [CommRing R]
    (Λ : (ι → R) →ₗ[R] (κ → R)) {σ : Finset ι} (e : σ ≃ κ)
    (hσ : ∃ r : (κ → R) →ₗ[R] (σ → R), r.comp (Λ.faceRestrict σ) = LinearMap.id) :
    ∃ Λ' : (ι → R) →ₗ[R] (κ → R), Λ.IsDJEquiv Λ' ∧
      ∀ i : σ, Λ' (Pi.classicalSingle i.1 1) = Pi.classicalSingle (e i) 1 := by
  let f := LinearEquiv.ofBijective (Λ.faceRestrict σ)
    (bijective_faceRestrict_of_exists_leftInverse e hσ)
  let φ := f.symm.trans (LinearEquiv.funCongrLeft R R e.symm)
  refine ⟨φ.toLinearMap.comp Λ, ⟨φ, rfl⟩, fun i ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← faceRestrict_classicalSingle Λ σ i 1]
  have hf : f.symm (Λ.faceRestrict σ (Pi.classicalSingle i 1)) = Pi.classicalSingle i 1 :=
    f.symm_apply_apply _
  ext k; change f.symm (Λ.faceRestrict σ (Pi.classicalSingle i 1)) (e.symm k) = _
  rw [hf]; by_cases hk : k = e i
  · subst hk; simp
  · rw [Pi.classicalSingle_eq_of_ne (fun h ↦ hk (by rw [← h, e.apply_symm_apply])),
      Pi.classicalSingle_eq_of_ne hk]
end LinearMap

namespace PreAbstractSimplicialComplex
section Colorability
variable {ι : Type*}

/-- `K` is `n`-toric-colorable if it admits a unimodularly split map `(ι → ℤ) →ₗ[ℤ] (Fin n → ℤ)`. -/
def IsToricColorable (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∃ Λ : (ι → ℤ) →ₗ[ℤ] (Fin n → ℤ), K.IsUnimodularlySplit Λ

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsToricColorable`. -/
lemma isToricColorable_def (K : PreAbstractSimplicialComplex ι) (n : ℕ) :
    K.IsToricColorable n = ∃ Λ : (ι → ℤ) →ₗ[ℤ] (Fin n → ℤ), K.IsUnimodularlySplit Λ := rfl

/-- Characterization of `n`-toric colorability via an integral unimodularly split map. -/
@[grind =] theorem isToricColorable_iff {K : PreAbstractSimplicialComplex ι} {n : ℕ} :
    K.IsToricColorable n ↔ ∃ Λ : (ι → ℤ) →ₗ[ℤ] (Fin n → ℤ), K.IsUnimodularlySplit Λ := Iff.rfl

/-- `K` is mod-$2$ `n`-colorable if it admits a unimodularly split map into `Fin n → ZMod 2`. -/
def IsMod2Colorable (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∃ Λ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2), K.IsUnimodularlySplit Λ

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsMod2Colorable`. -/
lemma isMod2Colorable_def (K : PreAbstractSimplicialComplex ι) (n : ℕ) :
    K.IsMod2Colorable n =
      ∃ Λ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2), K.IsUnimodularlySplit Λ := rfl

/-- Characterization of mod-$2$ `n`-colorability via a `ZMod 2`-linear unimodularly split map. -/
@[grind =] theorem isMod2Colorable_iff {K : PreAbstractSimplicialComplex ι} {n : ℕ} :
    K.IsMod2Colorable n ↔
      ∃ Λ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2), K.IsUnimodularlySplit Λ := Iff.rfl

/-- Mod-$2$ `n`-colorability is equivalent to facewise `ZMod 2`-linear independence. -/
theorem isMod2Colorable_iff_exists_linearIndependent {K : PreAbstractSimplicialComplex ι} {n : ℕ} :
    K.IsMod2Colorable n ↔ ∃ Λ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
      ∀ σ ∈ K, LinearIndependent (ZMod 2) (fun i : σ ↦ Λ (Pi.classicalSingle i.1 1)) :=
  exists_congr fun _ ↦ by
    rw [isUnimodularlySplit_def, LinearMap.isUnimodularlySplit_iff_linearIndependent]
    exact ⟨fun h σ hσ ↦ h σ (K.coe_mem_faceIdeal_iff.mpr (Or.inr hσ)), fun h σ hσ ↦
      (K.coe_mem_faceIdeal_iff.mp hσ).elim (fun h0 ↦ h0 ▸ linearIndependent_empty_type) (h σ)⟩

/-- Unimodular splitting on a complex `K` descends from `Λ` to `Λ.modTwoReduction`. -/
theorem IsUnimodularlySplit.modTwoReduction [Fintype ι] {κ : Type*} [Finite κ]
    {K : PreAbstractSimplicialComplex ι} {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)}
    (hΛ : K.IsUnimodularlySplit Λ) : K.IsUnimodularlySplit Λ.modTwoReduction :=
  LinearMap.IsUnimodularlySplit.modTwoReduction hΛ

/-- Every finite-vertex `n`-toric-colorable complex is mod-$2$ `n`-colorable. -/
theorem IsToricColorable.isMod2Colorable [Finite ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hK : K.IsToricColorable n) : K.IsMod2Colorable n := by
  cases nonempty_fintype ι; obtain ⟨Λ, hΛ⟩ := hK; exact ⟨Λ.modTwoReduction, hΛ.modTwoReduction⟩

/-- Antitonicity of `n`-toric colorability under subcomplex inclusion `K₁ ≤ K₂`. -/
theorem IsToricColorable.mono {K₁ K₂ : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hK : K₁ ≤ K₂) (h : K₂.IsToricColorable n) : K₁.IsToricColorable n :=
  let ⟨Λ, hΛ⟩ := h; ⟨Λ, hΛ.mono (faceIdeal_mono hK)⟩

/-- Antitonicity of mod-$2$ `n`-colorability under subcomplex inclusion `K₁ ≤ K₂`. -/
theorem IsMod2Colorable.mono {K₁ K₂ : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hK : K₁ ≤ K₂) (h : K₂.IsMod2Colorable n) : K₁.IsMod2Colorable n :=
  let ⟨Λ, hΛ⟩ := h; ⟨Λ, hΛ.mono (faceIdeal_mono hK)⟩

/-- Every face of an `n`-toric-colorable complex has cardinality at most `n`. -/
theorem IsToricColorable.card_le {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (h : K.IsToricColorable n) {σ : Finset ι} (hσ : σ ∈ K) : σ.card ≤ n :=
  let ⟨_, hΛ⟩ := h; by simpa using hΛ.card_le σ (K.coe_mem_faceIdeal_iff.mpr (Or.inr hσ))

/-- Every face of a mod-$2$ `n`-colorable complex has cardinality at most `n`. -/
theorem IsMod2Colorable.card_le {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (h : K.IsMod2Colorable n) {σ : Finset ι} (hσ : σ ∈ K) : σ.card ≤ n :=
  let ⟨_, hΛ⟩ := h; by simpa using hΛ.card_le σ (K.coe_mem_faceIdeal_iff.mpr (Or.inr hσ))

/-- Unimodular splitting on a complex `K` is invariant under D--J equivalence. -/
theorem isUnimodularlySplit_congr_djEquiv {κ R : Type*} [Semiring R]
    {K : PreAbstractSimplicialComplex ι} {Λ₁ Λ₂ : (ι → R) →ₗ[R] (κ → R)}
    (h : Λ₁.IsDJEquiv Λ₂) : K.IsUnimodularlySplit Λ₁ ↔ K.IsUnimodularlySplit Λ₂ :=
  h.isUnimodularlySplit_iff K.faceIdeal

/-- Standard form on a face `σ ∈ K` of size `n` over any commutative ring `R`. -/
theorem exists_isDJEquiv_std_on_face {R : Type*} [CommRing R] {n : ℕ}
    {K : PreAbstractSimplicialComplex ι} {Λ : (ι → R) →ₗ[R] (Fin n → R)}
    (hΛ : K.IsUnimodularlySplit Λ) {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card = n) :
    ∃ (e : σ ≃ Fin n) (Λ' : (ι → R) →ₗ[R] (Fin n → R)),
      Λ.IsDJEquiv Λ' ∧ K.IsUnimodularlySplit Λ' ∧
        ∀ i : σ, Λ' (Pi.classicalSingle i.1 1) = Pi.classicalSingle (e i) 1 := by
  let e : σ ≃ Fin n := Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hcard)
  obtain ⟨Λ', hdj, hstd⟩ := Λ.exists_isDJEquiv_std_on_face e (isUnimodularlySplit_iff.mp hΛ σ hσ)
  exact ⟨e, Λ', hdj, (isUnimodularlySplit_congr_djEquiv hdj).mp hΛ, hstd⟩

/-- Relabeling invariance of `IsUnimodularlySplit` along a vertex bijection `e : α ≃ β`. -/
theorem isUnimodularlySplit_map_equiv_iff {α β R M : Type*} [DecidableEq β]
    [Semiring R] [AddCommMonoid M] [Module R M]
    (K : PreAbstractSimplicialComplex α) (e : α ≃ β) (Λ : (β → R) →ₗ[R] M) :
    (K.map e).IsUnimodularlySplit Λ ↔
      K.IsUnimodularlySplit (Λ.comp (LinearEquiv.funCongrLeft R R e.symm).toLinearMap) := by
  classical
  let Λ' := Λ.comp (LinearEquiv.funCongrLeft R R e.symm).toLinearMap
  let eσ (σ : Finset α) : σ ≃ (σ.image e) :=
    ⟨fun i ↦ ⟨e i.1, Finset.mem_image_of_mem e i.2⟩,
     fun j ↦ ⟨e.symm j.1, by
       obtain ⟨a, ha, h⟩ := Finset.mem_image.mp j.2; rwa [← h, e.symm_apply_apply]⟩,
     fun i ↦ Subtype.ext (e.symm_apply_apply i.1), fun j ↦ Subtype.ext (e.apply_symm_apply j.1)⟩
  have hface (σ : Finset α) : Λ'.faceRestrict σ = (Λ.faceRestrict (σ.image e)).comp
      (LinearEquiv.funCongrLeft R R (eσ σ).symm).toLinearMap := LinearMap.ext fun u ↦ by
    simp only [Λ', LinearMap.faceRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    congr 1; ext b; by_cases hb : b ∈ σ.image e
    · have ha : e.symm b ∈ σ := by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; simpa using ha
      change LinearMap.zeroExtend R (σ : Set α) u (e.symm b) = _
      rw [LinearMap.zeroExtend_apply_mem u ha, LinearMap.zeroExtend_apply_mem _ hb]; rfl
    · have ha : e.symm b ∉ σ := fun h ↦ hb (by simpa using Finset.mem_image_of_mem e h)
      change LinearMap.zeroExtend R (σ : Set α) u (e.symm b) = _
      rw [LinearMap.zeroExtend_apply_notMem u ha, LinearMap.zeroExtend_apply_notMem _ hb]
  rw [isUnimodularlySplit_iff, isUnimodularlySplit_iff]
  refine ⟨fun h σ hσ ↦ ?_, fun h τ ⟨σ, hσ, hτ⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := h (σ.image e) ⟨σ, hσ, rfl⟩
    let eqv := LinearEquiv.funCongrLeft R R (eσ σ)
    refine ⟨eqv.toLinearMap.comp r, LinearMap.ext fun u ↦ ?_⟩
    have h2 : (Λ.comp (LinearEquiv.funCongrLeft R R e.symm).toLinearMap).faceRestrict σ u =
        Λ.faceRestrict (σ.image e) (eqv.symm u) := by
      change Λ'.faceRestrict σ u = _
      rw [hface σ, LinearMap.comp_apply]; rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h2]
    exact (congrArg eqv (LinearMap.congr_fun hr (eqv.symm u))).trans (eqv.apply_symm_apply u)
  · subst hτ; obtain ⟨r, hr⟩ := h σ hσ
    let eqv := LinearEquiv.funCongrLeft R R (eσ σ)
    refine ⟨eqv.symm.toLinearMap.comp r, LinearMap.ext fun v ↦ ?_⟩
    have h2 : Λ'.faceRestrict σ (eqv v) = Λ.faceRestrict (σ.image e) v := by
      rw [hface σ, LinearMap.comp_apply]; exact congrArg _ (eqv.symm_apply_apply v)
    have h1 := LinearMap.congr_fun hr (eqv v); rw [LinearMap.comp_apply, h2] at h1
    exact (congrArg eqv.symm h1).trans (eqv.symm_apply_apply v)

private lemma exists_isUnimodularlySplit_map_equiv_iff {α β R : Type*} [DecidableEq β] [Semiring R]
    (K : PreAbstractSimplicialComplex α) (e : α ≃ β) (n : ℕ) :
    (∃ Λ : (β → R) →ₗ[R] (Fin n → R), (K.map e).IsUnimodularlySplit Λ) ↔
      ∃ Λ : (α → R) →ₗ[R] (Fin n → R), K.IsUnimodularlySplit Λ :=
  ⟨fun ⟨Λ, hΛ⟩ ↦ ⟨_, (isUnimodularlySplit_map_equiv_iff K e Λ).mp hΛ⟩,
   fun ⟨Λ, hΛ⟩ ↦ ⟨Λ.comp (LinearEquiv.funCongrLeft R R e).toLinearMap, by
      rw [isUnimodularlySplit_map_equiv_iff]; convert hΛ using 1
      exact LinearMap.ext fun u ↦ congrArg Λ (funext fun a ↦ by simp)⟩⟩

/-- Relabeling invariance of `n`-toric colorability along a vertex bijection `e : α ≃ β`. -/
theorem isToricColorable_map_equiv_iff {α β : Type*} [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (e : α ≃ β) (n : ℕ) :
    (K.map e).IsToricColorable n ↔ K.IsToricColorable n :=
  exists_isUnimodularlySplit_map_equiv_iff (R := ℤ) K e n

/-- Relabeling invariance of mod-$2$ `n`-colorability along a vertex bijection `e : α ≃ β`. -/
theorem isMod2Colorable_map_equiv_iff {α β : Type*} [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (e : α ≃ β) (n : ℕ) :
    (K.map e).IsMod2Colorable n ↔ K.IsMod2Colorable n :=
  exists_isUnimodularlySplit_map_equiv_iff (R := ZMod 2) K e n
end Colorability
end PreAbstractSimplicialComplex

/-! ### 2. Dual Characteristic Map (DCM) and Binary Matroid Gale Duality -/

namespace Matrix
section DCM
variable {n p : ℕ} (M : Matrix (Fin n) (Fin p) (ZMod 2))

/-- Standard binary characteristic matrix `[I_n | M]`. -/
def stdCharMatrix : Matrix (Fin n) (Fin n ⊕ Fin p) (ZMod 2) := Matrix.fromCols 1 M

/-- Definitional unfolding of `Matrix.stdCharMatrix`. -/
lemma stdCharMatrix_def : stdCharMatrix M = Matrix.fromCols 1 M := rfl

/-- Left identity-block entries of `Matrix.stdCharMatrix M`. -/
@[simp, grind =] lemma stdCharMatrix_apply_inl (i j : Fin n) :
    stdCharMatrix M i (Sum.inl j) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j := rfl

/-- Right block entries of `Matrix.stdCharMatrix M`. -/
@[simp, grind =] lemma stdCharMatrix_apply_inr (i : Fin n) (k : Fin p) :
    stdCharMatrix M i (Sum.inr k) = M i k := rfl

/-- Standard binary characteristic linear map induced by `stdCharMatrix M`. -/
def stdCharMap : ((Fin n ⊕ Fin p) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  (stdCharMatrix M).mulVecLin

/-- Definitional unfolding of `Matrix.stdCharMap`. -/
lemma stdCharMap_def : stdCharMap M = (stdCharMatrix M).mulVecLin := rfl

/-- Evaluation of `Matrix.stdCharMap M` as matrix-vector multiplication. -/
lemma stdCharMap_apply (u : Fin n ⊕ Fin p → ZMod 2) :
    stdCharMap M u = (stdCharMatrix M).mulVec u := rfl

/-- `Matrix.stdCharMap M` sends the `x`-th basis vector to the `x`-th column of `[I_n | M]`. -/
@[simp, grind =] theorem stdCharMap_classicalSingle (x : Fin n ⊕ Fin p) :
    stdCharMap M (Pi.classicalSingle x 1) = (stdCharMatrix M)ᵀ x := by
  ext i; rw [stdCharMap_apply, Matrix.mulVec, dotProduct, transpose_apply, Finset.sum_eq_single x]
    <;> simp_all

/-- Dual characteristic matrix `[M ; I_p]`. -/
def dualCharMatrix : Matrix (Fin n ⊕ Fin p) (Fin p) (ZMod 2) := Matrix.fromRows M 1

/-- Definitional unfolding of `Matrix.dualCharMatrix`. -/
lemma dualCharMatrix_def : dualCharMatrix M = Matrix.fromRows M 1 := rfl

/-- Top block entries of `Matrix.dualCharMatrix M`. -/
@[simp, grind =] lemma dualCharMatrix_apply_inl (i : Fin n) (k : Fin p) :
    dualCharMatrix M (Sum.inl i) k = M i k := rfl

/-- Bottom identity-block entries of `Matrix.dualCharMatrix M`. -/
@[simp, grind =] lemma dualCharMatrix_apply_inr (k l : Fin p) :
    dualCharMatrix M (Sum.inr k) l = (1 : Matrix (Fin p) (Fin p) (ZMod 2)) k l := rfl

/-- Orthogonality `[I_n | M] * [M ; I_p] = 0` over `ZMod 2`. -/
@[simp] theorem stdCharMatrix_mul_dualCharMatrix : stdCharMatrix M * dualCharMatrix M = 0 := by
  rw [stdCharMatrix_def, dualCharMatrix_def, Matrix.fromCols_mul_fromRows, Matrix.one_mul,
    Matrix.mul_one]
  ext i k; simp only [Matrix.add_apply, Matrix.zero_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl; rw [← two_mul, h2, zero_mul]

/-- Binary vector matroid of columns of `[I_n | M]` on `Fin n ⊕ Fin p`. -/
def charBinaryMatroid : Matroid (Fin n ⊕ Fin p) :=
  Matroid.vectorMatroid (ZMod 2) (fun j ↦ (stdCharMatrix M)ᵀ j) Set.univ

/-- Definitional unfolding of `Matrix.charBinaryMatroid`. -/
lemma charBinaryMatroid_def : charBinaryMatroid M =
    Matroid.vectorMatroid (ZMod 2) (fun j ↦ (stdCharMatrix M)ᵀ j) Set.univ := rfl

/-- The ground set of `Matrix.charBinaryMatroid M` is `Set.univ`. -/
@[simp, grind =] lemma charBinaryMatroid_ground : (charBinaryMatroid M).E = Set.univ := rfl

/-- Independence in `charBinaryMatroid M` is linear independence of the indexed columns. -/
@[simp, grind =] lemma charBinaryMatroid_indep_iff {I : Set (Fin n ⊕ Fin p)} :
    (charBinaryMatroid M).Indep I ↔
      LinearIndependent (ZMod 2) (fun x : I ↦ (stdCharMatrix M)ᵀ x.1) := by
  rw [charBinaryMatroid_def, Matroid.vectorMatroid_indep_iff, and_iff_right (Set.subset_univ I)]

/-- Binary vector matroid of rows of `[M ; I_p]` on `Fin n ⊕ Fin p`. -/
def dualBinaryMatroid : Matroid (Fin n ⊕ Fin p) :=
  Matroid.vectorMatroid (ZMod 2) (fun j ↦ dualCharMatrix M j) Set.univ

/-- Definitional unfolding of `Matrix.dualBinaryMatroid`. -/
lemma dualBinaryMatroid_def : dualBinaryMatroid M =
    Matroid.vectorMatroid (ZMod 2) (fun j ↦ dualCharMatrix M j) Set.univ := rfl

/-- The ground set of `Matrix.dualBinaryMatroid M` is `Set.univ`. -/
@[simp, grind =] lemma dualBinaryMatroid_ground : (dualBinaryMatroid M).E = Set.univ := rfl

/-- Independence in `dualBinaryMatroid M` is linear independence of the indexed rows. -/
@[simp, grind =] lemma dualBinaryMatroid_indep_iff {I : Set (Fin n ⊕ Fin p)} :
    (dualBinaryMatroid M).Indep I ↔
      LinearIndependent (ZMod 2) (fun x : I ↦ dualCharMatrix M x.1) := by
  rw [dualBinaryMatroid_def, Matroid.vectorMatroid_indep_iff, and_iff_right (Set.subset_univ I)]

/-- **Linear Gale Duality Theorem**: `(dualBinaryMatroid M)✶ = charBinaryMatroid M`. -/
theorem dual_dualBinaryMatroid_eq : (dualBinaryMatroid M)✶ = charBinaryMatroid M := by
  classical
  have hinjD : Function.Injective (dualCharMatrix M).mulVecLin := fun _ _ h ↦ funext fun k ↦ by
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using congrFun h (Sum.inr k)
  have hker : LinearMap.range (dualCharMatrix M).mulVecLin = LinearMap.ker (stdCharMap M) := by
    refine Submodule.eq_of_le_of_finrank_eq (by
      rintro _ ⟨w, rfl⟩; rw [LinearMap.mem_ker, stdCharMap_apply]
      change (stdCharMatrix M).mulVec ((dualCharMatrix M).mulVec w) = 0
      rw [Matrix.mulVec_mulVec, stdCharMatrix_mul_dualCharMatrix, Matrix.zero_mulVec]) ?_
    have hsurj : Function.Surjective (stdCharMap M) := fun v ↦ ⟨Sum.elim v 0, by
      ext i; simp [stdCharMap_apply, Matrix.mulVec, dotProduct, Matrix.one_apply]⟩
    have hr1 := LinearMap.finrank_range_of_inj hinjD
    have hr2 := LinearMap.finrank_range_add_finrank_ker (stdCharMap M)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hr2
    rw [hr1, Module.finrank_pi, Fintype.card_fin]; omega
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  rw [Matroid.dual_indep_iff_exists (Set.subset_univ I), charBinaryMatroid_indep_iff]
  have hspan_mat : (∃ B, (dualBinaryMatroid M).IsBase B ∧ Disjoint I B) ↔
      Submodule.span (ZMod 2) ((fun j ↦ dualCharMatrix M j) '' Iᶜ) = ⊤ := by
    have hex : (∃ B, (dualBinaryMatroid M).IsBase B ∧ Disjoint I B) ↔
        (dualBinaryMatroid M).Spanning Iᶜ := by
      rw [Matroid.spanning_iff_exists_isBase_subset (Set.subset_univ Iᶜ)]
      exact exists_congr fun _ ↦ and_congr_right fun _ ↦
        ⟨fun hd _ hxB hxI ↦ Set.disjoint_left.mp hd hxI hxB,
         fun hsub ↦ Set.disjoint_left.mpr fun _ hxI hxB ↦ hsub hxB hxI⟩
    rw [hex, Matroid.spanning_iff_closure_eq, dualBinaryMatroid_def,
      Matroid.vectorMatroid_closure_eq, Matroid.vectorMatroid_ground, Set.inter_univ]
    refine ⟨fun h ↦ eq_top_iff.mpr fun w _ ↦ ?_, fun h ↦ by ext x; simp [h]⟩
    rw [Pi.eq_sum_classicalSingle w]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    have hmem : dualCharMatrix M (Sum.inr k) ∈
        Submodule.span (ZMod 2) ((fun j ↦ dualCharMatrix M j) '' Iᶜ) := by
      have := Set.ext_iff.mp h (Sum.inr k); simpa using this.mpr trivial
    convert hmem using 1; ext l
    by_cases hlk : l = k <;> [subst hlk; skip] <;> simp [*, Ne.symm]
  let N : Matrix (↑(Iᶜ : Set (Fin n ⊕ Fin p))) (Fin p) (ZMod 2) :=
    Matrix.of fun y k ↦ dualCharMatrix M y.1 k
  have hspan_iff : Submodule.span (ZMod 2) ((fun j ↦ dualCharMatrix M j) '' Iᶜ) = ⊤ ↔
      Function.Injective N.mulVecLin := by
    have hrangeN : LinearMap.range Nᵀ.mulVecLin =
        Submodule.span (ZMod 2) ((fun j ↦ dualCharMatrix M j) '' Iᶜ) := by
      rw [Matrix.range_mulVecLin, Submodule.span_eq_span]
      · rintro _ ⟨y, rfl⟩; exact Submodule.subset_span ⟨y.1, y.2, by ext k; simp [N]⟩
      · rintro _ ⟨x, hx, rfl⟩; exact Submodule.subset_span ⟨⟨x, hx⟩, by ext k; simp [N]⟩
    have h1 : LinearMap.range Nᵀ.mulVecLin = ⊤ ↔ Nᵀ.rank = p :=
      ⟨fun h ↦ by rw [Matrix.rank, h, finrank_top, Module.finrank_pi, Fintype.card_fin],
       fun h ↦ Submodule.eq_top_of_finrank_eq (by
         rw [← Matrix.rank, h, Module.finrank_pi, Fintype.card_fin])⟩
    have h2 : Function.Injective N.mulVecLin ↔ N.rank = p := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := ZMod 2)]
      have hrk := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
      rw [← Matrix.rank, Module.finrank_pi, Fintype.card_fin] at hrk; omega
    rw [← hrangeN, h1, h2, Matrix.rank_transpose]
  have hli_iff : LinearIndependent (ZMod 2) (fun x : I ↦ (stdCharMatrix M)ᵀ x.1) ↔
      Function.Injective ((stdCharMap M).faceRestrict I) := by
    rw [Fintype.linearIndependent_iff, injective_iff_map_eq_zero]
    refine forall_congr' fun u ↦ ?_
    have hsum : ∑ x : I, u x • (stdCharMatrix M)ᵀ x.1 = (stdCharMap M).faceRestrict I u := by
      ext i; rw [Finset.sum_apply, LinearMap.faceRestrict_apply, stdCharMap_apply, Matrix.mulVec,
        dotProduct]
      conv_rhs =>
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ I), add_comm,
          Finset.sum_eq_zero (fun x _ ↦ by
            rw [LinearMap.zeroExtend_apply_notMem u x.2, mul_zero]),
          zero_add]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [LinearMap.zeroExtend_apply_mem u x.2, Pi.smul_apply, smul_eq_mul, transpose_apply,
          mul_comm]
    rw [hsum]; exact ⟨fun h h0 ↦ funext (h h0), fun h h0 x ↦ congrFun (h h0) x⟩
  rw [hspan_mat, hspan_iff, hli_iff, injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  refine ⟨fun hN u hu ↦ ?_, fun hA w hw ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hker.ge hu
    have hNw : N.mulVecLin w = 0 := funext fun ⟨y, hy⟩ ↦ by
      have hwy := congrFun hw y; rw [LinearMap.zeroExtend_apply_notMem u hy] at hwy
      simpa [N, Matrix.mulVec, dotProduct] using hwy
    rw [hN w hNw, map_zero] at hw; ext ⟨x, hx⟩
    simpa [LinearMap.zeroExtend_apply_mem u hx] using (congrFun hw x).symm
  · let u : I → ZMod 2 := fun x ↦ (dualCharMatrix M).mulVecLin w x.1
    have hzero : LinearMap.zeroExtend (ZMod 2) I u = (dualCharMatrix M).mulVecLin w := by
      ext y; by_cases hy : y ∈ I
      · rw [LinearMap.zeroExtend_apply_mem u hy]
      · rw [LinearMap.zeroExtend_apply_notMem u hy]
        simpa [N, Matrix.mulVec, dotProduct] using (congrFun hw ⟨y, hy⟩).symm
    have hAu : (stdCharMap M).faceRestrict I u = 0 := by
      rw [LinearMap.faceRestrict_apply, hzero]; exact hker.le ⟨w, rfl⟩
    exact hinjD (by rw [← hzero, hA u hAu, map_zero, map_zero])

/-- **Linear Gale Duality Theorem**: `(charBinaryMatroid M)✶ = dualBinaryMatroid M`. -/
theorem dual_charBinaryMatroid_eq : (charBinaryMatroid M)✶ = dualBinaryMatroid M := by
  rw [← dual_dualBinaryMatroid_eq M, Matroid.dual_dual]

private lemma isBase_vectorMatroid_fin_iff {α : Type*} [Finite α] {d : ℕ}
    (v : α → Fin d → ZMod 2) {σ : Finset α} (hcard : σ.card = d) :
    (Matroid.vectorMatroid (ZMod 2) v Set.univ).IsBase (σ : Set α) ↔
      LinearIndependent (ZMod 2) (fun i : σ ↦ v i.1) := by
  classical cases nonempty_fintype α
  refine ⟨fun hB ↦ hB.indep.2, fun hli ↦ Matroid.isBase_iff_maximal_indep.mpr
    ⟨⟨Set.subset_univ _, hli⟩, fun J hJ hσJ ↦ ?_⟩⟩
  let _ : Fintype J := Fintype.ofFinite J
  have hle : Fintype.card J ≤ d := by
    have := hJ.2.fintype_card_le_finrank; rwa [Module.finrank_pi, Fintype.card_fin] at this
  have heq : σ = J.toFinset := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ Set.mem_toFinset.mpr (hσJ hx)) (by simpa [hcard, Set.toFinset_card] using hle)
  exact fun _ hxJ ↦ Finset.mem_coe.mpr (heq ▸ Set.mem_toFinset.mpr hxJ)

/-- *Cofacet basis characterization*: for `σ` of size `n`, columns of `[I_n | M]` on `σ` are
linearly independent iff rows of `[M ; I_p]` on `σᶜ` are linearly independent. -/
theorem linearIndependent_stdCharMatrix_iff_dualCharMatrix_compl
    {σ : Finset (Fin n ⊕ Fin p)} (hcard : σ.card = n) :
    LinearIndependent (ZMod 2) (fun i : σ ↦ (stdCharMatrix M)ᵀ i.1) ↔
      LinearIndependent (ZMod 2) (fun j : (σᶜ : Finset (Fin n ⊕ Fin p)) ↦
        dualCharMatrix M j.1) := by
  have hcompl_card : (σᶜ : Finset (Fin n ⊕ Fin p)).card = p := by
    have hsum := Finset.card_add_card_compl σ
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard] at hsum; omega
  rw [← isBase_vectorMatroid_fin_iff (fun j ↦ (stdCharMatrix M)ᵀ j) hcard,
    ← isBase_vectorMatroid_fin_iff (fun j ↦ dualCharMatrix M j) hcompl_card,
    ← charBinaryMatroid_def, ← dualBinaryMatroid_def, ← dual_charBinaryMatroid_eq M,
    Matroid.dual_isBase_iff (Set.subset_univ _), charBinaryMatroid_ground]
  convert Iff.rfl; ext x; simp
end DCM
end Matrix

namespace PreAbstractSimplicialComplex
/-- `K` is unimodularly split by `Matrix.stdCharMap M` iff every face of `K` is independent in
`Matrix.charBinaryMatroid M`. -/
theorem isUnimodularlySplit_stdCharMap_iff_indep_char {n p : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n ⊕ Fin p)) (M : Matrix (Fin n) (Fin p) (ZMod 2)) :
    K.IsUnimodularlySplit (Matrix.stdCharMap M) ↔
      ∀ σ ∈ K, (Matrix.charBinaryMatroid M).Indep (σ : Set (Fin n ⊕ Fin p)) := by
  rw [isUnimodularlySplit_def, LinearMap.isUnimodularlySplit_iff_linearIndependent]
  exact ⟨fun h σ hσ ↦ (Matrix.charBinaryMatroid_indep_iff M).mpr (by
      simpa [Matrix.stdCharMap_classicalSingle] using
        h σ (K.coe_mem_faceIdeal_iff.mpr (Or.inr hσ))),
    fun h σ hσ ↦ (K.coe_mem_faceIdeal_iff.mp hσ).elim (fun h0 ↦ h0 ▸ linearIndependent_empty_type)
      fun hmem ↦ by
        simpa [Matrix.stdCharMap_classicalSingle] using
          (Matrix.charBinaryMatroid_indep_iff M).mp (h σ hmem)⟩

/-- **Linear Matroid Characterization of Binary Characteristic Maps**: `K` is unimodularly split
by `Matrix.stdCharMap M` iff every face is independent in `(Matrix.dualBinaryMatroid M)✶`. -/
theorem isUnimodularlySplit_stdCharMap_iff_indep_dual {n p : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n ⊕ Fin p)) (M : Matrix (Fin n) (Fin p) (ZMod 2)) :
    K.IsUnimodularlySplit (Matrix.stdCharMap M) ↔
      ∀ σ ∈ K, (Matrix.dualBinaryMatroid M)✶.Indep (σ : Set (Fin n ⊕ Fin p)) := by
  rw [Matrix.dual_dualBinaryMatroid_eq M]; exact K.isUnimodularlySplit_stdCharMap_iff_indep_char M
end PreAbstractSimplicialComplex

/-! ### 3. Symmetric-Group Action on DCM and IDCM Matrices -/

namespace Matrix
section IDCM
variable {n p : ℕ}

/-- `M` is an *injective dual characteristic matrix* (IDCM) if `dualCharMatrix M` is injective. -/
def IsIDCMMatrix (M : Matrix (Fin n) (Fin p) (ZMod 2)) : Prop :=
  Function.Injective (dualCharMatrix M)

/-- Definitional unfolding of `Matrix.IsIDCMMatrix`. -/
lemma isIDCMMatrix_def (M : Matrix (Fin n) (Fin p) (ZMod 2)) :
    IsIDCMMatrix M = Function.Injective (dualCharMatrix M) := rfl

/-- Characterization of `Matrix.IsIDCMMatrix M` as injectivity of `Matrix.dualCharMatrix M`. -/
@[grind =] theorem isIDCMMatrix_iff {M : Matrix (Fin n) (Fin p) (ZMod 2)} :
    IsIDCMMatrix M ↔ Function.Injective (dualCharMatrix M) := Iff.rfl

/-- Row-level characterization of `Matrix.IsIDCMMatrix`. -/
theorem isIDCMMatrix_iff_rows {M : Matrix (Fin n) (Fin p) (ZMod 2)} :
    IsIDCMMatrix M ↔ Function.Injective M ∧
      ∀ (i : Fin n) (k : Fin p), M i ≠ (1 : Matrix (Fin p) (Fin p) (ZMod 2)) k := by
  refine ⟨fun hinj ↦ ⟨fun _ _ h ↦ Sum.inl.inj (hinj h), fun _ _ h ↦ Sum.inl_ne_inr (hinj h)⟩,
    fun ⟨hMinj, hdisj⟩ x y hxy ↦ ?_⟩
  rcases x with i₁ | k₁ <;> rcases y with i₂ | k₂
  · exact congrArg Sum.inl (hMinj hxy)
  · exact False.elim (hdisj i₁ k₂ hxy)
  · exact False.elim (hdisj i₂ k₁ hxy.symm)
  · refine congrArg Sum.inr ?_; by_contra hne; have h1 := congrFun hxy k₁; simp [Ne.symm hne] at h1

/-- `M` is a *nonzero IDCM matrix* if it is IDCM and has no zero row. -/
def IsNonzeroIDCMMatrix (M : Matrix (Fin n) (Fin p) (ZMod 2)) : Prop :=
  Function.Injective (dualCharMatrix M) ∧ ∀ i : Fin n, M i ≠ 0

/-- Definitional unfolding of `Matrix.IsNonzeroIDCMMatrix`. -/
lemma isNonzeroIDCMMatrix_def (M : Matrix (Fin n) (Fin p) (ZMod 2)) :
    IsNonzeroIDCMMatrix M = (Function.Injective (dualCharMatrix M) ∧ ∀ i : Fin n, M i ≠ 0) := rfl

/-- Characterization of `IsNonzeroIDCMMatrix M` as `IsIDCMMatrix M` with no zero row. -/
@[grind =] theorem isNonzeroIDCMMatrix_iff {M : Matrix (Fin n) (Fin p) (ZMod 2)} :
    IsNonzeroIDCMMatrix M ↔ IsIDCMMatrix M ∧ ∀ i : Fin n, M i ≠ 0 := Iff.rfl

/-- Every nonzero IDCM matrix is an IDCM matrix. -/
theorem IsNonzeroIDCMMatrix.isIDCMMatrix {M : Matrix (Fin n) (Fin p) (ZMod 2)}
    (h : IsNonzeroIDCMMatrix M) : IsIDCMMatrix M := h.1

/-- $\mathfrak{S}_n \times \mathfrak{S}_p$-action permuting rows and columns of `M`. -/
def idcmPermAct (s : Equiv.Perm (Fin n)) (t : Equiv.Perm (Fin p))
    (M : Matrix (Fin n) (Fin p) (ZMod 2)) : Matrix (Fin n) (Fin p) (ZMod 2) := M.submatrix s t

/-- Definitional unfolding of `Matrix.idcmPermAct`. -/
lemma idcmPermAct_def (s : Equiv.Perm (Fin n)) (t : Equiv.Perm (Fin p))
    (M : Matrix (Fin n) (Fin p) (ZMod 2)) : idcmPermAct s t M = M.submatrix s t := rfl

/-- Entrywise evaluation of `Matrix.idcmPermAct`. -/
@[simp, grind =] lemma idcmPermAct_apply (s : Equiv.Perm (Fin n)) (t : Equiv.Perm (Fin p))
    (M : Matrix (Fin n) (Fin p) (ZMod 2)) (i : Fin n) (k : Fin p) :
    idcmPermAct s t M i k = M (s i) (t k) := rfl

/-- The identity pair `(1, 1)` acts trivially under `Matrix.idcmPermAct`. -/
@[simp] lemma idcmPermAct_one_one (M : Matrix (Fin n) (Fin p) (ZMod 2)) :
    idcmPermAct 1 1 M = M := rfl

variable (s : Equiv.Perm (Fin n)) (t : Equiv.Perm (Fin p)) (M : Matrix (Fin n) (Fin p) (ZMod 2))
/-- `Matrix.idcmPermAct` preserves `IsIDCMMatrix` in both directions. -/
theorem isIDCMMatrix_idcmPermAct_iff : IsIDCMMatrix (idcmPermAct s t M) ↔ IsIDCMMatrix M := by
  have hrow (x : Fin n ⊕ Fin p) (k : Fin p) :
      dualCharMatrix (idcmPermAct s t M) x k = dualCharMatrix M (Equiv.sumCongr s t x) (t k) := by
    rcases x with _ | _ <;> [rfl; simp [Matrix.one_apply]]
  refine ⟨fun h x y hxy ↦ (Equiv.sumCongr s t).symm.injective
      (h (funext fun k ↦ by rw [hrow, hrow, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                            exact congrFun hxy (t k))),
    fun h x y hxy ↦ (Equiv.sumCongr s t).injective (h (funext fun k ↦ by
      have hk := congrFun hxy (t.symm k); rw [hrow, hrow] at hk; simpa using hk))⟩

/-- The $\mathfrak{S}_n \times \mathfrak{S}_p$-action `idcmPermAct` preserves `IsIDCMMatrix`. -/
theorem IsIDCMMatrix.idcmPermAct {M : Matrix (Fin n) (Fin p) (ZMod 2)} (h : IsIDCMMatrix M) :
    IsIDCMMatrix (idcmPermAct s t M) := (isIDCMMatrix_idcmPermAct_iff s t M).mpr h

/-- `Matrix.idcmPermAct` preserves `IsNonzeroIDCMMatrix` in both directions. -/
theorem isNonzeroIDCMMatrix_idcmPermAct_iff :
    IsNonzeroIDCMMatrix (idcmPermAct s t M) ↔ IsNonzeroIDCMMatrix M := by
  rw [isNonzeroIDCMMatrix_iff, isNonzeroIDCMMatrix_iff, isIDCMMatrix_idcmPermAct_iff]
  exact and_congr_right fun _ ↦ ⟨fun h i h0 ↦ h (s.symm i) (by ext k; simp [h0]),
    fun h i h0 ↦ h (s i) (by ext k; simpa using congrFun h0 (t.symm k))⟩

/-- The $\mathfrak{S}_n \times \mathfrak{S}_p$-action preserves `IsNonzeroIDCMMatrix`. -/
theorem IsNonzeroIDCMMatrix.idcmPermAct {M : Matrix (Fin n) (Fin p) (ZMod 2)}
    (h : IsNonzeroIDCMMatrix M) : IsNonzeroIDCMMatrix (idcmPermAct s t M) :=
  (isNonzeroIDCMMatrix_idcmPermAct_iff s t M).mpr h

/-- Bundled matroid isomorphism `charBinaryMatroid M ≃ charBinaryMatroid (idcmPermAct s t M)`
realized by `Equiv.sumCongr s.symm t.symm`. -/
def charBinaryMatroidIdcmPermActIso :
    (charBinaryMatroid M).Iso (charBinaryMatroid (idcmPermAct s t M)) :=
  let e := Equiv.sumCongr s.symm t.symm
  let g : (charBinaryMatroid M).E ≃ (charBinaryMatroid (idcmPermAct s t M)).E :=
    e.subtypeEquiv fun _ ↦ by simp
  let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) s
  Matroid.Iso.ofForallIndep g fun I ↦ by
    rw [charBinaryMatroid_indep_iff, charBinaryMatroid_indep_iff]
    let eI : ↑((↑) '' I : Set (Fin n ⊕ Fin p)) ≃ ↑((↑) '' (g '' I) : Set (Fin n ⊕ Fin p)) :=
      ⟨fun x ↦ ⟨e x.1, let ⟨w, hw, hwx⟩ := x.2; ⟨g w, ⟨w, hw, rfl⟩, hwx ▸ rfl⟩⟩,
       fun y ↦ ⟨e.symm y.1,
         let ⟨_, ⟨w, hw, rfl⟩, hwy⟩ := y.2; ⟨w, hw, hwy ▸ (e.symm_apply_apply _).symm⟩⟩,
       fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩
    have hfun : (fun y : ↑((↑) '' (g '' I) : Set (Fin n ⊕ Fin p)) ↦
          (stdCharMatrix (idcmPermAct s t M))ᵀ y.1) ∘ eI =
        φ.toLinearMap ∘ (fun x : ↑((↑) '' I : Set (Fin n ⊕ Fin p)) ↦ (stdCharMatrix M)ᵀ x.1) := by
      funext ⟨x, _⟩; rcases x with j | k <;> ext i
      · change (stdCharMatrix (idcmPermAct s t M)) i (e (Sum.inl j)) =
          (stdCharMatrix M) (s i) (Sum.inl j)
        simp [e, Matrix.one_apply, Equiv.eq_symm_apply]
      · change (stdCharMatrix (idcmPermAct s t M)) i (e (Sum.inr k)) =
          (stdCharMatrix M) (s i) (Sum.inr k)
        simp [e]
    rw [← linearIndependent_equiv eI, hfun]
    exact (LinearMap.linearIndependent_iff φ.toLinearMap (LinearEquiv.ker φ)).symm

/-- Underlying vertex bijection of `Matrix.charBinaryMatroidIdcmPermActIso`. -/
@[grind =] lemma charBinaryMatroidIdcmPermActIso_toEquiv_val (x : (charBinaryMatroid M).E) :
    ((charBinaryMatroidIdcmPermActIso s t M).toEquiv x).1 = Equiv.sumCongr s.symm t.symm x.1 := rfl

/-- Matrices in the same $\mathfrak{S}_n \times \mathfrak{S}_p$-orbit induce isomorphic binary
characteristic matroids. -/
theorem charBinaryMatroid_idcmPermAct_iso :
    Nonempty ((charBinaryMatroid M).Iso (charBinaryMatroid (idcmPermAct s t M))) :=
  ⟨charBinaryMatroidIdcmPermActIso s t M⟩

/-- Matrices in the same $\mathfrak{S}_n \times \mathfrak{S}_p$-orbit induce isomorphic dual
binary matroids. -/
theorem dualBinaryMatroid_idcmPermAct_iso :
    Nonempty ((dualBinaryMatroid M).Iso (dualBinaryMatroid (idcmPermAct s t M))) := by
  rw [← dual_charBinaryMatroid_eq M, ← dual_charBinaryMatroid_eq (idcmPermAct s t M)]
  exact ⟨(charBinaryMatroidIdcmPermActIso s t M).dual⟩
end IDCM
end Matrix

/-! ### 4. Canonical Characteristic Map Constructions: Join, Link Projection, and Wedge Lift -/

namespace LinearMap
section SumCharMap
variable {α β κ₁ κ₂ R : Type*} [Semiring R]
  (Λ₁ : (α → R) →ₗ[R] (κ₁ → R)) (Λ₂ : (β → R) →ₗ[R] (κ₂ → R))

/-- Direct-sum characteristic map `(α ⊕ β → R) →ₗ[R] (κ₁ ⊕ κ₂ → R)` from `Λ₁` and `Λ₂`. -/
def sumCharMap : (α ⊕ β → R) →ₗ[R] (κ₁ ⊕ κ₂ → R) where
  toFun u := Sum.elim (Λ₁ (u ∘ Sum.inl)) (Λ₂ (u ∘ Sum.inr))
  map_add' _ _ := by
    ext (j | j) <;> [exact congrFun (map_add Λ₁ _ _) j; exact congrFun (map_add Λ₂ _ _) j]
  map_smul' c _ := by
    ext (j | j) <;> [exact congrFun (map_smul Λ₁ c _) j; exact congrFun (map_smul Λ₂ c _) j]

/-- Definitional unfolding of `LinearMap.sumCharMap`. -/
lemma sumCharMap_def (u : α ⊕ β → R) :
    sumCharMap Λ₁ Λ₂ u = Sum.elim (Λ₁ (u ∘ Sum.inl)) (Λ₂ (u ∘ Sum.inr)) := rfl

/-- Left-summand coordinate evaluation of `LinearMap.sumCharMap`. -/
@[simp, grind =] lemma sumCharMap_apply_inl (u : α ⊕ β → R) (j : κ₁) :
    sumCharMap Λ₁ Λ₂ u (Sum.inl j) = Λ₁ (u ∘ Sum.inl) j := rfl

/-- Right-summand coordinate evaluation of `LinearMap.sumCharMap`. -/
@[simp, grind =] lemma sumCharMap_apply_inr (u : α ⊕ β → R) (j : κ₂) :
    sumCharMap Λ₁ Λ₂ u (Sum.inr j) = Λ₂ (u ∘ Sum.inr) j := rfl
end SumCharMap

section LinkProjection
variable {ι κ R : Type*} [CommRing R] (Λ : (ι → R) →ₗ[R] (κ → R)) (v : ι)
  (φ : (κ → R) →ₗ[R] R) (hφ : φ (Λ (Pi.classicalSingle v 1)) = 1)

/-- Projection of `Λ` onto `LinearMap.ker φ` along `Λ (e_v)`, given `φ (Λ (e_v)) = 1`. -/
noncomputable def linkProjCharMap : (ι → R) →ₗ[R] LinearMap.ker φ :=
  (LinearMap.id - LinearMap.smulRight φ (Λ (Pi.classicalSingle v 1))).codRestrict
    (LinearMap.ker φ) (fun y ↦ by rw [LinearMap.mem_ker]; simp [map_sub, map_smul, hφ]) |>.comp Λ

/-- Definitional unfolding of `LinearMap.linkProjCharMap` in the ambient codomain. -/
lemma linkProjCharMap_def (u : ι → R) :
    (linkProjCharMap Λ v φ hφ u).1 = Λ u - φ (Λ u) • Λ (Pi.classicalSingle v 1) := rfl

/-- Coercion of `LinearMap.linkProjCharMap Λ v φ hφ u` into `κ → R`. -/
@[simp, grind =] lemma coe_linkProjCharMap_apply (u : ι → R) :
    ((linkProjCharMap Λ v φ hφ u : LinearMap.ker φ) : κ → R) =
      Λ u - φ (Λ u) • Λ (Pi.classicalSingle v 1) := rfl

/-- `LinearMap.linkProjCharMap` annihilates the distinguished basis vector `e_v`. -/
@[simp] lemma linkProjCharMap_classicalSingle_self :
    linkProjCharMap Λ v φ hφ (Pi.classicalSingle v 1) = 0 := by
  apply Subtype.ext; rw [coe_linkProjCharMap_apply, hφ, one_smul, sub_self]; rfl
end LinkProjection

section WedgeCharMap
variable {ι R : Type*} [CommRing R] {m : ℕ} (v : ι) (Λ₁ Λ₂ : (ι → R) →ₗ[R] (Fin (m + 1) → R))

/-- Wedge characteristic map `λ ∧_v μ : (Option ι → R) →ₗ[R] (Fin (m + 2) → R)` built from
`Λ₁, Λ₂ : (ι → R) →ₗ[R] (Fin (m + 1) → R)` along vertex `v : ι`. -/
noncomputable def wedgeCharMap : (Option ι → R) →ₗ[R] (Fin (m + 2) → R) where
  toFun u := Fin.cons (Λ₁ (fun i ↦ u (some i)) 0)
    (Fin.cons (Λ₂ (fun i ↦ @ite _ (i = v) (Classical.propDecidable _) (u none) (u (some i))) 0)
      (fun j : Fin m ↦ Λ₁ (fun i ↦ u (some i)) j.succ))
  map_add' u₁ u₂ := by
    ext k; refine Fin.cases (congrFun (map_add Λ₁ _ _) 0) (Fin.cases ?_
      (fun j ↦ congrFun (map_add Λ₁ _ _) j.succ)) k
    exact congrFun ((congrArg Λ₂ (funext fun i ↦ by by_cases h : i = v <;> simp [h])).trans
      (map_add Λ₂ _ _)) 0
  map_smul' c u := by
    ext k; refine Fin.cases (congrFun (map_smul Λ₁ c _) 0) (Fin.cases ?_
      (fun j ↦ congrFun (map_smul Λ₁ c _) j.succ)) k
    exact congrFun ((congrArg Λ₂ (funext fun i ↦ by by_cases h : i = v <;> simp [h])).trans
      (map_smul Λ₂ c _)) 0

/-- Definitional unfolding of `LinearMap.wedgeCharMap`. -/
lemma wedgeCharMap_def (u : Option ι → R) :
    wedgeCharMap v Λ₁ Λ₂ u = Fin.cons (Λ₁ (fun i ↦ u (some i)) 0)
      (Fin.cons (Λ₂ (fun i ↦ @ite _ (i = v) (Classical.propDecidable _) (u none) (u (some i))) 0)
        (fun j : Fin m ↦ Λ₁ (fun i ↦ u (some i)) j.succ)) := rfl

/-- Coordinate `0` of `LinearMap.wedgeCharMap v Λ₁ Λ₂`. -/
@[simp, grind =] lemma wedgeCharMap_apply_zero (u : Option ι → R) :
    wedgeCharMap v Λ₁ Λ₂ u 0 = Λ₁ (fun i ↦ u (some i)) 0 := rfl

/-- Coordinate `1` of `LinearMap.wedgeCharMap v Λ₁ Λ₂`. -/
@[simp, grind =] lemma wedgeCharMap_apply_one (u : Option ι → R) :
    wedgeCharMap v Λ₁ Λ₂ u 1 =
      Λ₂ (fun i ↦ @ite _ (i = v) (Classical.propDecidable _) (u none) (u (some i))) 0 := rfl

/-- Higher coordinates `j + 2` of `LinearMap.wedgeCharMap v Λ₁ Λ₂`. -/
@[simp, grind =] lemma wedgeCharMap_apply_succ_succ (u : Option ι → R) (j : Fin m) :
    wedgeCharMap v Λ₁ Λ₂ u j.succ.succ = Λ₁ (fun i ↦ u (some i)) j.succ := rfl

/-- Canonical self-wedge characteristic map `λ ∧_v λ` on `Option ι → R`. -/
noncomputable def canonicalWedgeCharMap (Λ : (ι → R) →ₗ[R] (Fin (m + 1) → R)) :
    (Option ι → R) →ₗ[R] (Fin (m + 2) → R) := wedgeCharMap v Λ Λ

/-- Definitional unfolding of `LinearMap.canonicalWedgeCharMap`. -/
@[simp, grind =] lemma canonicalWedgeCharMap_def (Λ : (ι → R) →ₗ[R] (Fin (m + 1) → R)) :
    canonicalWedgeCharMap v Λ = wedgeCharMap v Λ Λ := rfl
end WedgeCharMap
end LinearMap

namespace PreAbstractSimplicialComplex
section JoinConstruction
/-- Unimodular splitting passes to `K.join L` via `LinearMap.sumCharMap`. -/
theorem IsUnimodularlySplit.join {α β κ₁ κ₂ R : Type*} [Semiring R]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {Λ₁ : (α → R) →ₗ[R] (κ₁ → R)} {Λ₂ : (β → R) →ₗ[R] (κ₂ → R)}
    (hK : K.IsUnimodularlySplit Λ₁) (hL : L.IsUnimodularlySplit Λ₂) :
    (K.join L).IsUnimodularlySplit (LinearMap.sumCharMap Λ₁ Λ₂) := by
  rw [isUnimodularlySplit_iff]; intro σ hσ
  obtain ⟨_, hleft, hright⟩ := mem_join_iff.mp hσ
  obtain ⟨r₁, hr₁⟩ := LinearMap.isUnimodularlySplit_iff.mp hK σ.toLeft
    (K.coe_mem_faceIdeal_iff.mpr hleft)
  obtain ⟨r₂, hr₂⟩ := LinearMap.isUnimodularlySplit_iff.mp hL σ.toRight
    (L.coe_mem_faceIdeal_iff.mpr hright)
  let r : (κ₁ ⊕ κ₂ → R) →ₗ[R] (σ → R) :=
    ⟨⟨fun v x ↦ match x with
        | ⟨Sum.inl a, ha⟩ => r₁ (v ∘ Sum.inl) ⟨a, Finset.mem_toLeft.mpr ha⟩
        | ⟨Sum.inr b, hb⟩ => r₂ (v ∘ Sum.inr) ⟨b, Finset.mem_toRight.mpr hb⟩,
      fun _ _ ↦ by
        ext ⟨_ | _, _⟩ <;> [exact congrFun (map_add r₁ _ _) _; exact congrFun (map_add r₂ _ _) _]⟩,
     fun c _ ↦ by
       ext ⟨_ | _, _⟩ <;>
         [exact congrFun (map_smul r₁ c _) _; exact congrFun (map_smul r₂ c _) _]⟩
  refine ⟨r, LinearMap.ext fun u ↦ funext fun x ↦ ?_⟩
  rcases x with ⟨a | b, hx⟩
  · let uL : σ.toLeft → R := fun x ↦ u ⟨Sum.inl x.1, Finset.mem_toLeft.mp x.2⟩
    have hc : ((LinearMap.sumCharMap Λ₁ Λ₂).faceRestrict σ u) ∘ Sum.inl =
        Λ₁.faceRestrict σ.toLeft uL := funext fun j ↦ congrFun (congrArg Λ₁ (funext fun a' ↦ by
      dsimp only [Function.comp_apply]; by_cases ha : a' ∈ σ.toLeft
      · rw [LinearMap.zeroExtend_apply_mem u (Finset.mem_toLeft.mp ha),
          LinearMap.zeroExtend_apply_mem uL ha]
      · rw [LinearMap.zeroExtend_apply_notMem u (mt Finset.mem_toLeft.mpr ha),
          LinearMap.zeroExtend_apply_notMem uL ha])) j
    exact (congrFun (congrArg r₁ hc) ⟨a, Finset.mem_toLeft.mpr hx⟩).trans
      (congrFun (LinearMap.congr_fun hr₁ uL) ⟨a, Finset.mem_toLeft.mpr hx⟩)
  · let uR : σ.toRight → R := fun x ↦ u ⟨Sum.inr x.1, Finset.mem_toRight.mp x.2⟩
    have hc : ((LinearMap.sumCharMap Λ₁ Λ₂).faceRestrict σ u) ∘ Sum.inr =
        Λ₂.faceRestrict σ.toRight uR := funext fun j ↦ congrFun (congrArg Λ₂ (funext fun b' ↦ by
      dsimp only [Function.comp_apply]; by_cases hb : b' ∈ σ.toRight
      · rw [LinearMap.zeroExtend_apply_mem u (Finset.mem_toRight.mp hb),
          LinearMap.zeroExtend_apply_mem uR hb]
      · rw [LinearMap.zeroExtend_apply_notMem u (mt Finset.mem_toRight.mpr hb),
          LinearMap.zeroExtend_apply_notMem uR hb])) j
    exact (congrFun (congrArg r₂ hc) ⟨b, Finset.mem_toRight.mpr hx⟩).trans
      (congrFun (LinearMap.congr_fun hr₂ uR) ⟨b, Finset.mem_toRight.mpr hx⟩)

private lemma exists_isUnimodularlySplit_join {α β R : Type*} [Semiring R]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {n₁ n₂ : ℕ}
    (hK : ∃ Λ₁ : (α → R) →ₗ[R] (Fin n₁ → R), K.IsUnimodularlySplit Λ₁)
    (hL : ∃ Λ₂ : (β → R) →ₗ[R] (Fin n₂ → R), L.IsUnimodularlySplit Λ₂) :
    ∃ Λ : (α ⊕ β → R) →ₗ[R] (Fin (n₁ + n₂) → R), (K.join L).IsUnimodularlySplit Λ := by
  obtain ⟨Λ₁, hΛ₁⟩ := hK; obtain ⟨Λ₂, hΛ₂⟩ := hL
  refine ⟨(LinearEquiv.funCongrLeft R R finSumFinEquiv.symm).toLinearMap.comp
    (LinearMap.sumCharMap Λ₁ Λ₂), ?_⟩
  rw [isUnimodularlySplit_def, LinearMap.isUnimodularlySplit_comp_equiv_iff]; exact hΛ₁.join hΛ₂

/-- Toric colorability is subadditive under simplicial joins. -/
theorem IsToricColorable.join {α β : Type*} {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {n₁ n₂ : ℕ}
    (hK : K.IsToricColorable n₁) (hL : L.IsToricColorable n₂) :
    (K.join L).IsToricColorable (n₁ + n₂) := exists_isUnimodularlySplit_join hK hL

/-- Mod-$2$ colorability is subadditive under simplicial joins. -/
theorem IsMod2Colorable.join {α β : Type*} {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {n₁ n₂ : ℕ}
    (hK : K.IsMod2Colorable n₁) (hL : L.IsMod2Colorable n₂) :
    (K.join L).IsMod2Colorable (n₁ + n₂) := exists_isUnimodularlySplit_join hK hL
end JoinConstruction

section LinkConstruction
/-- Projecting `Λ` onto `LinearMap.ker φ` yields a unimodularly split map on `K.link {v}`. -/
theorem IsUnimodularlySplit.link_singleton_ker {ι κ R : Type*} [DecidableEq ι] [CommRing R]
    {K : PreAbstractSimplicialComplex ι} {Λ : (ι → R) →ₗ[R] (κ → R)}
    (hΛ : K.IsUnimodularlySplit Λ) {v : ι} (φ : (κ → R) →ₗ[R] R)
    (hφ : φ (Λ (Pi.classicalSingle v 1)) = 1) :
    (K.link {v}).IsUnimodularlySplit (LinearMap.linkProjCharMap Λ v φ hφ) := by
  rw [isUnimodularlySplit_iff]; intro ρ hρ
  obtain ⟨_, hdisj, hunion⟩ := mem_link.mp hρ
  have hvρ : v ∉ ρ := Finset.disjoint_singleton_right.mp hdisj
  obtain ⟨r, hr⟩ := isUnimodularlySplit_iff.mp hΛ (ρ ∪ {v}) hunion
  let r' : LinearMap.ker φ →ₗ[R] (ρ → R) :=
    ⟨⟨fun z i ↦ r z.1 ⟨i.1, Finset.mem_union_left {v} i.2⟩, fun _ _ ↦ by ext i; simp⟩,
      fun _ _ ↦ by ext i; simp⟩
  refine ⟨r', LinearMap.ext fun u ↦ funext fun i ↦ ?_⟩
  let u' : (ρ ∪ {v} : Finset ι) → R :=
    fun x ↦ if hx : x.1 ∈ ρ then u ⟨x.1, hx⟩ else -(φ (Λ.faceRestrict ρ u))
  have hext : LinearMap.zeroExtend R ((ρ ∪ {v} : Finset ι) : Set ι) u' =
      LinearMap.zeroExtend R (ρ : Set ι) u -
        φ (Λ.faceRestrict ρ u) • Pi.classicalSingle v (1 : R) := by
    ext x; by_cases hxρ : x ∈ ρ
    · have hxv : x ≠ v := fun h ↦ hvρ (h ▸ hxρ)
      simp [LinearMap.zeroExtend_apply_mem u' (Finset.mem_union_left {v} hxρ),
        LinearMap.zeroExtend_apply_mem u hxρ, Pi.classicalSingle_eq_of_ne hxv, u', hxρ]
    · by_cases hxv : x = v
      · subst hxv
        have hmem : x ∈ ((ρ ∪ {x} : Finset ι) : Set ι) := by simp
        simp [LinearMap.zeroExtend_apply_mem u' hmem, LinearMap.zeroExtend_apply_notMem u hxρ,
          u', hxρ]
      · have hnot : x ∉ ((ρ ∪ {v} : Finset ι) : Set ι) := by simp [hxρ, hxv]
        simp [LinearMap.zeroExtend_apply_notMem u' hnot, LinearMap.zeroExtend_apply_notMem u hxρ,
          Pi.classicalSingle_eq_of_ne hxv]
  have hval : ((LinearMap.linkProjCharMap Λ v φ hφ).faceRestrict ρ u).1 =
      Λ.faceRestrict ((ρ ∪ {v} : Finset ι) : Set ι) u' := by
    rw [LinearMap.faceRestrict_apply, LinearMap.coe_linkProjCharMap_apply,
      LinearMap.faceRestrict_apply, hext, map_sub, map_smul]; rfl
  simpa [r', hval, u', i.2] using
    congrFun (LinearMap.congr_fun hr u') ⟨i.1, Finset.mem_union_left {v} i.2⟩

/-- Over any PID `R` (in particular `ℤ` and `ZMod 2`), a unimodularly split map into
`Fin (n + 1) → R` projects at `{v} ∈ K` to one on `K.link {v}` into `Fin n → R`. -/
theorem exists_isUnimodularlySplit_link_singleton {ι R : Type*} [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : ℕ}
    {K : PreAbstractSimplicialComplex ι} {Λ : (ι → R) →ₗ[R] (Fin (n + 1) → R)}
    (hΛ : K.IsUnimodularlySplit Λ) {v : ι} (hv : ({v} : Finset ι) ∈ K) :
    ∃ Λ' : (ι → R) →ₗ[R] (Fin n → R), (K.link {v}).IsUnimodularlySplit Λ' := by
  obtain ⟨r, hr⟩ := isUnimodularlySplit_iff.mp hΛ {v} hv
  let v0 : (({v} : Finset ι) : Set ι) := ⟨v, Finset.mem_coe.mpr (Finset.mem_singleton_self v)⟩
  let φ : (Fin (n + 1) → R) →ₗ[R] R :=
    ⟨⟨fun y ↦ r y v0, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  have hφ : φ (Λ (Pi.classicalSingle v 1)) = 1 := by
    have h1 := congrFun (LinearMap.congr_fun hr (Pi.classicalSingle v0 1)) v0
    rw [LinearMap.comp_apply, LinearMap.faceRestrict_classicalSingle] at h1
    simpa [φ, v0] using h1
  let splitEquiv : (Fin (n + 1) → R) ≃ₗ[R] R × LinearMap.ker φ :=
    { toFun := fun y ↦ (φ y, ⟨y - φ y • Λ (Pi.classicalSingle v 1), by
        simp [LinearMap.mem_ker, map_sub, map_smul, hφ]⟩)
      invFun := fun p ↦ p.1 • Λ (Pi.classicalSingle v 1) + p.2.1
      left_inv := fun _ ↦ by simp
      right_inv := fun ⟨_, ⟨_, hz⟩⟩ ↦ by
        ext <;> simp [map_add, map_smul, hφ, LinearMap.mem_ker.mp hz]
      map_add' := fun _ _ ↦ by ext <;> simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by ext <;> simp [mul_smul]; ring }
  have : Module.Finite R (LinearMap.ker φ) :=
    have := Module.Finite.equiv splitEquiv
    Module.Finite.of_surjective (LinearMap.snd R R (LinearMap.ker φ)) Prod.snd_surjective
  have : Module.Free R (LinearMap.ker φ) := Module.free_of_finite_type_torsion_free'
  have hrank : Module.finrank R (LinearMap.ker φ) = n := by
    have h1 := splitEquiv.finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_prod, Module.finrank_self] at h1; omega
  let b := Module.Free.chooseBasis R (LinearMap.ker φ)
  let e : LinearMap.ker φ ≃ₗ[R] (Fin n → R) := b.equivFun.trans
    (LinearEquiv.funCongrLeft R R (Fintype.equivFinOfCardEq
      (by rw [← Module.finrank_eq_card_basis b, hrank])).symm)
  exact ⟨e.toLinearMap.comp (LinearMap.linkProjCharMap Λ v φ hφ), by
    rw [isUnimodularlySplit_def, LinearMap.isUnimodularlySplit_comp_equiv_iff]
    exact hΛ.link_singleton_ker φ hφ⟩

/-- If `{v} ∈ K` and `K` is `(n + 1)`-toric-colorable, then `K.link {v}` is
`n`-toric-colorable. -/
theorem IsToricColorable.link_singleton {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {n : ℕ} {v : ι}
    (hv : ({v} : Finset ι) ∈ K) (hK : K.IsToricColorable (n + 1)) :
    (K.link {v}).IsToricColorable n :=
  let ⟨_, hΛ⟩ := hK; exists_isUnimodularlySplit_link_singleton hΛ hv

/-- If `{v} ∈ K` and `K` is mod-$2$ `(n + 1)`-colorable, then `K.link {v}` is mod-$2$
`n`-colorable. -/
theorem IsMod2Colorable.link_singleton {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {n : ℕ} {v : ι}
    (hv : ({v} : Finset ι) ∈ K) (hK : K.IsMod2Colorable (n + 1)) :
    (K.link {v}).IsMod2Colorable n :=
  let ⟨_, hΛ⟩ := hK; exists_isUnimodularlySplit_link_singleton hΛ hv
end LinkConstruction

section WedgeConstruction
/-- *Wedge lifting theorem on wedge faces*: if `Λ₁, Λ₂ : R^ι → R^{m+1}` over a commutative ring
`R` are unimodularly split on `K`, send `e_v ↦ e_0`, and agree outside coordinate `0`, then
`LinearMap.wedgeCharMap v Λ₁ Λ₂` has a left inverse on every wedge face `τ : Finset (Option ι)`. -/
theorem IsUnimodularlySplit.wedgeFace {ι R : Type*} [CommRing R] {m : ℕ}
    {K : PreAbstractSimplicialComplex ι} {v : ι} {Λ₁ Λ₂ : (ι → R) →ₗ[R] (Fin (m + 1) → R)}
    (h₁ : K.IsUnimodularlySplit Λ₁) (h₂ : K.IsUnimodularlySplit Λ₂)
    (hv₁ : Λ₁ (Pi.classicalSingle v 1) = Pi.classicalSingle 0 1)
    (hv₂ : Λ₂ (Pi.classicalSingle v 1) = Pi.classicalSingle 0 1)
    (hcompat : ∀ (u : ι → R) (j : Fin m), Λ₁ u j.succ = Λ₂ u j.succ)
    {τ : Finset (Option ι)}
    (hτ : {i : ι | some i ∈ τ ∧ (i ≠ v ∨ (some v ∈ τ ∧ none ∈ τ))} ∈ K.faceIdeal) :
    ∃ r : (Fin (m + 2) → R) →ₗ[R] (τ → R),
      r.comp ((LinearMap.wedgeCharMap v Λ₁ Λ₂).faceRestrict τ) = LinearMap.id := by
  classical
  let W := LinearMap.wedgeCharMap v Λ₁ Λ₂
  let σ0 : Finset ι := τ.filterMap id (fun a₁ a₂ _ _ _ ↦ by cases a₁ <;> cases a₂ <;> simp_all)
  have hmem0 (i : ι) : i ∈ σ0 ↔ some i ∈ τ := by simp [σ0]
  by_cases hnone : none ∈ τ
  · have hσ_coe : (σ0 : Set ι) = {i : ι | some i ∈ τ ∧ (i ≠ v ∨ (some v ∈ τ ∧ none ∈ τ))} := by
      ext i; simp only [Finset.mem_coe, hmem0, Set.mem_ofPred_eq]
      exact ⟨fun hi ↦ ⟨hi, if hiv : i = v then Or.inr ⟨hiv ▸ hi, hnone⟩ else Or.inl hiv⟩, (·.1)⟩
    obtain ⟨r₁, hr₁⟩ := LinearMap.isUnimodularlySplit_iff.mp h₁ σ0 (hσ_coe ▸ hτ)
    let skip : (Fin (m + 2) → R) →ₗ[R] (Fin (m + 1) → R) :=
      ⟨⟨fun y ↦ Fin.cons (y 0) (fun j : Fin m ↦ y j.succ.succ),
        fun _ _ ↦ funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k⟩,
       fun _ _ ↦ funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k⟩
    let liftRest : (σ0 → R) →ₗ[R] (ι → R) :=
      ⟨⟨fun w i ↦ if hi : i ∈ σ0 ∧ i ≠ v then w ⟨i, hi.1⟩ else 0,
        fun _ _ ↦ by ext i; by_cases hi : i ∈ σ0 ∧ i ≠ v <;> simp [hi]⟩,
       fun _ _ ↦ by ext i; by_cases hi : i ∈ σ0 ∧ i ≠ v <;> simp [hi]⟩
    let r : (Fin (m + 2) → R) →ₗ[R] (τ → R) :=
      ⟨⟨fun y x ↦ match x with
          | ⟨none, _⟩ => y 1 - Λ₂ (liftRest (r₁ (skip y))) 0
          | ⟨some i, hi⟩ => r₁ (skip y) ⟨i, (hmem0 i).mpr hi⟩,
        fun _ _ ↦ by ext ⟨_ | _, _⟩ <;> [simp; simp]; ring⟩,
       fun _ _ ↦ by ext ⟨_ | _, _⟩ <;> [simp; simp]; ring⟩
    refine ⟨r, LinearMap.ext fun u ↦ funext fun x ↦ ?_⟩
    let uσ : σ0 → R := fun i ↦ u ⟨some i.1, (hmem0 i.1).mp i.2⟩
    have hL : (fun i : ι ↦ LinearMap.zeroExtend R (τ : Set (Option ι)) u (some i)) =
        LinearMap.zeroExtend R (σ0 : Set ι) uσ := funext fun i ↦ by
      by_cases hi : some i ∈ τ
      · rw [LinearMap.zeroExtend_apply_mem u hi,
          LinearMap.zeroExtend_apply_mem uσ ((hmem0 i).mpr hi)]
      · rw [LinearMap.zeroExtend_apply_notMem u hi,
          LinearMap.zeroExtend_apply_notMem uσ (mt (hmem0 i).mp hi)]
    have hr₁_eq : r₁ (skip (W.faceRestrict τ u)) = uσ := by
      have hskip : skip (W.faceRestrict τ u) = Λ₁.faceRestrict σ0 uσ := funext fun k ↦
        Fin.cases
          (by rw [LinearMap.faceRestrict_apply, LinearMap.faceRestrict_apply]; simp [W, skip, hL])
          (fun _ ↦ by
            rw [LinearMap.faceRestrict_apply, LinearMap.faceRestrict_apply]; simp [W, skip, hL])
          k
      rw [hskip]; exact LinearMap.congr_fun hr₁ uσ
    rcases x with ⟨_ | i, hx⟩
    · have hR : (fun i : ι ↦ @ite _ (i = v) (Classical.propDecidable _)
            (LinearMap.zeroExtend R (τ : Set (Option ι)) u none)
            (LinearMap.zeroExtend R (τ : Set (Option ι)) u (some i))) =
          u ⟨none, hx⟩ • Pi.classicalSingle v (1 : R) + liftRest uσ := funext fun i ↦ by
        by_cases hiv : i = v
        · subst hiv; simp [liftRest, LinearMap.zeroExtend_apply_mem u hx]
        · by_cases hi : some i ∈ τ
          · simp only [hiv, ↓reduceIte]; rw [LinearMap.zeroExtend_apply_mem u hi]
            simp [hiv, liftRest, uσ, (hmem0 i).mpr hi]
          · simp only [hiv, ↓reduceIte]; rw [LinearMap.zeroExtend_apply_notMem u hi]
            simp [hiv, liftRest, mt (hmem0 i).mp hi]
      change (W.faceRestrict τ u) 1 - Λ₂ (liftRest (r₁ (skip _))) 0 = u ⟨none, hx⟩
      rw [hr₁_eq, LinearMap.faceRestrict_apply, LinearMap.wedgeCharMap_apply_one, hR, map_add,
        map_smul, hv₂]; simp
    · exact congrFun hr₁_eq ⟨i, (hmem0 i).mpr hx⟩
  · let σ : Finset ι := σ0.erase v
    have hσ_coe : (σ : Set ι) = {i : ι | some i ∈ τ ∧ (i ≠ v ∨ (some v ∈ τ ∧ none ∈ τ))} := by
      ext i; simp [σ, hmem0, hnone, and_comm]
    obtain ⟨r₂, hr₂⟩ := LinearMap.isUnimodularlySplit_iff.mp h₂ σ (hσ_coe ▸ hτ)
    let tail : (Fin (m + 2) → R) →ₗ[R] (Fin (m + 1) → R) :=
      ⟨⟨Fin.tail, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let r : (Fin (m + 2) → R) →ₗ[R] (τ → R) :=
      ⟨⟨fun y x ↦ match x with
          | ⟨none, _⟩ => 0
          | ⟨some i, hi⟩ => if hiv : i = v then
              y 0 - Λ₁ (LinearMap.zeroExtend R (σ : Set ι) (r₂ (tail y))) 0
            else r₂ (tail y) ⟨i, Finset.mem_erase.mpr ⟨hiv, (hmem0 i).mpr hi⟩⟩,
        fun _ _ ↦ by
          ext ⟨_ | i, _⟩ <;> [simp; (by_cases hiv : i = v <;> [simp [hiv]; simp [hiv]]; ring)]⟩,
       fun _ _ ↦ by
        ext ⟨_ | i, _⟩ <;> [simp; (by_cases hiv : i = v <;> [simp [hiv]; simp [hiv]]; ring)]⟩
    refine ⟨r, LinearMap.ext fun u ↦ funext fun x ↦ ?_⟩
    let uσ : σ → R := fun i ↦ u ⟨some i.1, (hmem0 i.1).mp (Finset.mem_erase.mp i.2).2⟩
    have hv_not : v ∉ (σ : Set ι) := by simp [σ]
    have hR : (fun i : ι ↦ @ite _ (i = v) (Classical.propDecidable _)
          (LinearMap.zeroExtend R (τ : Set (Option ι)) u none)
          (LinearMap.zeroExtend R (τ : Set (Option ι)) u (some i))) =
        LinearMap.zeroExtend R (σ : Set ι) uσ := funext fun i ↦ by
      by_cases hiv : i = v
      · subst hiv
        simp [LinearMap.zeroExtend_apply_notMem u hnone,
          LinearMap.zeroExtend_apply_notMem uσ hv_not]
      · by_cases hi : some i ∈ τ
        · simp [hiv, LinearMap.zeroExtend_apply_mem u hi,
            LinearMap.zeroExtend_apply_mem uσ (Finset.mem_erase.mpr ⟨hiv, (hmem0 i).mpr hi⟩), uσ]
        · have hnot : i ∉ (σ : Set ι) := fun h ↦ hi ((hmem0 i).mp (Finset.mem_erase.mp h).2)
          simp [hiv, LinearMap.zeroExtend_apply_notMem u hi,
            LinearMap.zeroExtend_apply_notMem uσ hnot]
    have hL_split : (fun i : ι ↦ LinearMap.zeroExtend R (τ : Set (Option ι)) u (some i)) =
        LinearMap.zeroExtend R (τ : Set (Option ι)) u (some v) • Pi.classicalSingle v (1 : R) +
          LinearMap.zeroExtend R (σ : Set ι) uσ := funext fun i ↦ by
      by_cases hiv : i = v
      · subst hiv; simp [LinearMap.zeroExtend_apply_notMem uσ hv_not]
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.classicalSingle_eq_of_ne hiv, smul_zero,
          zero_add]
        simpa [hiv] using congrFun hR i
    have hr₂_eq : r₂ (tail (W.faceRestrict τ u)) = uσ := by
      have htail : tail (W.faceRestrict τ u) = Λ₂.faceRestrict σ uσ := funext fun k ↦
        Fin.cases (by rw [LinearMap.faceRestrict_apply, LinearMap.faceRestrict_apply]
                      change W _ 1 = _; rw [LinearMap.wedgeCharMap_apply_one, hR])
          (fun j ↦ by rw [LinearMap.faceRestrict_apply, LinearMap.faceRestrict_apply]
                      change W _ j.succ.succ = _
                      rw [LinearMap.wedgeCharMap_apply_succ_succ, hL_split, map_add, map_smul, hv₁,
                        Pi.add_apply, Pi.smul_apply,
                        Pi.classicalSingle_eq_of_ne (Fin.succ_ne_zero j), smul_zero, zero_add,
                        hcompat]) k
      rw [htail]; exact LinearMap.congr_fun hr₂ uσ
    rcases x with ⟨_ | i, hx⟩
    · exact False.elim (hnone hx)
    · by_cases hiv : i = v
      · subst hiv
        change (if _ : i = i then (W.faceRestrict τ u) 0 -
            Λ₁ (LinearMap.zeroExtend R (σ : Set ι) (r₂ (tail _))) 0 else _) = u ⟨some i, hx⟩
        simp only [↓reduceDIte]
        rw [hr₂_eq, LinearMap.faceRestrict_apply, LinearMap.wedgeCharMap_apply_zero, hL_split,
          map_add, map_smul, hv₁]; simp [LinearMap.zeroExtend_apply_mem u hx]
      · change (if _ : i = v then _ else r₂ (tail _) ⟨i, _⟩) = u ⟨some i, hx⟩
        simp only [hiv, ↓reduceDIte]; rw [hr₂_eq]

/-- The canonical self-wedge map `λ ∧_v λ` is unimodularly split on every wedge face `τ`. -/
theorem IsUnimodularlySplit.canonicalWedgeFace {ι R : Type*} [CommRing R] {m : ℕ}
    {K : PreAbstractSimplicialComplex ι} {v : ι} {Λ : (ι → R) →ₗ[R] (Fin (m + 1) → R)}
    (hΛ : K.IsUnimodularlySplit Λ) (hv : Λ (Pi.classicalSingle v 1) = Pi.classicalSingle 0 1)
    {τ : Finset (Option ι)}
    (hτ : {i : ι | some i ∈ τ ∧ (i ≠ v ∨ (some v ∈ τ ∧ none ∈ τ))} ∈ K.faceIdeal) :
    ∃ r : (Fin (m + 2) → R) →ₗ[R] (τ → R),
      r.comp ((LinearMap.canonicalWedgeCharMap v Λ).faceRestrict τ) = LinearMap.id :=
  hΛ.wedgeFace hΛ hv hv (fun _ _ ↦ rfl) hτ
end WedgeConstruction

/-! ### 5. Optimal and Weakly Optimal Partitions -/

section OptimalPartitions
variable {ι κ : Type*}

/-- An *optimal partition* for `(K, Λ)` over `ℤ` partitions the vertices of `K` into minimal
non-faces on which the columns of `Λ` sum to `0`. -/
def IsOptimalPartition (K : PreAbstractSimplicialComplex ι) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (P : Finset (Finset ι)) : Prop :=
  (P : Set (Finset ι)).PairwiseDisjoint id ∧ (∀ σ ∈ P, K.IsMinimalNonFace σ) ∧
  (∀ v, ({v} : Finset ι) ∈ K → ∃ σ ∈ P, v ∈ σ) ∧ (∀ σ ∈ P, ∀ v ∈ σ, ({v} : Finset ι) ∈ K) ∧
  ∀ σ ∈ P, ∑ i ∈ σ, Λ (Pi.classicalSingle i 1) = 0

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsOptimalPartition`. -/
lemma isOptimalPartition_def (K : PreAbstractSimplicialComplex ι) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (P : Finset (Finset ι)) : K.IsOptimalPartition Λ P =
      ((P : Set (Finset ι)).PairwiseDisjoint id ∧ (∀ σ ∈ P, K.IsMinimalNonFace σ) ∧
       (∀ v, ({v} : Finset ι) ∈ K → ∃ σ ∈ P, v ∈ σ) ∧ (∀ σ ∈ P, ∀ v ∈ σ, ({v} : Finset ι) ∈ K) ∧
       ∀ σ ∈ P, ∑ i ∈ σ, Λ (Pi.classicalSingle i 1) = 0) := rfl

/-- Characterization of `PreAbstractSimplicialComplex.IsOptimalPartition`. -/
@[grind =] theorem isOptimalPartition_iff {K : PreAbstractSimplicialComplex ι}
    {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)} {P : Finset (Finset ι)} : K.IsOptimalPartition Λ P ↔
      (P : Set (Finset ι)).PairwiseDisjoint id ∧ (∀ σ ∈ P, K.IsMinimalNonFace σ) ∧
      (∀ v, ({v} : Finset ι) ∈ K → ∃ σ ∈ P, v ∈ σ) ∧ (∀ σ ∈ P, ∀ v ∈ σ, ({v} : Finset ι) ∈ K) ∧
      ∀ σ ∈ P, ∑ i ∈ σ, Λ (Pi.classicalSingle i 1) = 0 := Iff.rfl

/-- A *weakly optimal partition* for `(K, Λ)` over `ZMod 2` partitions the vertices of `K` into
minimal non-faces on which the columns of `Λ` sum to `0` mod $2$. -/
def IsWeaklyOptimalPartition (K : PreAbstractSimplicialComplex ι)
    (Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (P : Finset (Finset ι)) : Prop :=
  (P : Set (Finset ι)).PairwiseDisjoint id ∧ (∀ σ ∈ P, K.IsMinimalNonFace σ) ∧
  (∀ v, ({v} : Finset ι) ∈ K → ∃ σ ∈ P, v ∈ σ) ∧ (∀ σ ∈ P, ∀ v ∈ σ, ({v} : Finset ι) ∈ K) ∧
  ∀ σ ∈ P, ∑ i ∈ σ, Λ (Pi.classicalSingle i 1) = 0

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsWeaklyOptimalPartition`. -/
lemma isWeaklyOptimalPartition_def (K : PreAbstractSimplicialComplex ι)
    (Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (P : Finset (Finset ι)) :
    K.IsWeaklyOptimalPartition Λ P =
      ((P : Set (Finset ι)).PairwiseDisjoint id ∧ (∀ σ ∈ P, K.IsMinimalNonFace σ) ∧
       (∀ v, ({v} : Finset ι) ∈ K → ∃ σ ∈ P, v ∈ σ) ∧ (∀ σ ∈ P, ∀ v ∈ σ, ({v} : Finset ι) ∈ K) ∧
       ∀ σ ∈ P, ∑ i ∈ σ, Λ (Pi.classicalSingle i 1) = 0) := rfl

/-- Characterization of `PreAbstractSimplicialComplex.IsWeaklyOptimalPartition`. -/
@[grind =] theorem isWeaklyOptimalPartition_iff {K : PreAbstractSimplicialComplex ι}
    {Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)} {P : Finset (Finset ι)} :
    K.IsWeaklyOptimalPartition Λ P ↔
      (P : Set (Finset ι)).PairwiseDisjoint id ∧ (∀ σ ∈ P, K.IsMinimalNonFace σ) ∧
      (∀ v, ({v} : Finset ι) ∈ K → ∃ σ ∈ P, v ∈ σ) ∧ (∀ σ ∈ P, ∀ v ∈ σ, ({v} : Finset ι) ∈ K) ∧
      ∀ σ ∈ P, ∑ i ∈ σ, Λ (Pi.classicalSingle i 1) = 0 := Iff.rfl

/-- Every optimal partition for `Λ` yields a weakly optimal partition for `Λ.modTwoReduction`. -/
theorem IsOptimalPartition.isWeaklyOptimalPartition [Fintype ι]
    {K : PreAbstractSimplicialComplex ι} {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)} {P : Finset (Finset ι)}
    (h : K.IsOptimalPartition Λ P) : K.IsWeaklyOptimalPartition Λ.modTwoReduction P := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun σ hσ ↦ ?_⟩
  ext j; rw [Finset.sum_apply, Pi.zero_apply]; simp_rw [LinearMap.modTwoReduction_classicalSingle]
  rw [← map_sum, ← Finset.sum_apply, h.2.2.2.2 σ hσ, Pi.zero_apply, map_zero]
end OptimalPartitions
end PreAbstractSimplicialComplex

namespace LinearMap
private lemma sum_comp_equiv_eq_zero_iff {ι κ R : Type*} [Semiring R]
    (e : (κ → R) ≃ₗ[R] (κ → R)) (Λ : (ι → R) →ₗ[R] (κ → R)) (σ : Finset ι) :
    ∑ i ∈ σ, (e.toLinearMap.comp Λ) (Pi.classicalSingle i 1) = 0 ↔
      ∑ i ∈ σ, Λ (Pi.classicalSingle i 1) = 0 := by
  have hsum : ∑ i ∈ σ, (e.toLinearMap.comp Λ) (Pi.classicalSingle i 1) =
      e (∑ i ∈ σ, Λ (Pi.classicalSingle i 1)) := by rw [map_sum]; rfl
  rw [hsum, map_eq_zero_iff e e.injective]

/-- D--J equivalent integral characteristic maps have the exact same optimal partitions. -/
theorem IsDJEquiv.isOptimalPartition_iff {ι κ : Type*} {Λ₁ Λ₂ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)}
    (h : Λ₁.IsDJEquiv Λ₂) (K : PreAbstractSimplicialComplex ι) (P : Finset (Finset ι)) :
    K.IsOptimalPartition Λ₁ P ↔ K.IsOptimalPartition Λ₂ P :=
  let ⟨e, he⟩ := h; he ▸ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun σ _ ↦ (sum_comp_equiv_eq_zero_iff e Λ₁ σ).symm

/-- D--J equivalent mod-$2$ characteristic maps have the exact same weakly optimal partitions. -/
theorem IsDJEquiv.isWeaklyOptimalPartition_iff {ι κ : Type*}
    {Λ₁ Λ₂ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)} (h : Λ₁.IsDJEquiv Λ₂)
    (K : PreAbstractSimplicialComplex ι) (P : Finset (Finset ι)) :
    K.IsWeaklyOptimalPartition Λ₁ P ↔ K.IsWeaklyOptimalPartition Λ₂ P :=
  let ⟨e, he⟩ := h; he ▸ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun σ _ ↦ (sum_comp_equiv_eq_zero_iff e Λ₁ σ).symm
end LinearMap

/-! ### 6. Concrete Nontrivial Witnesses -/

namespace Matrix
section DCMWitnesses
/-- Concrete `2 × 3` binary matrix with rows `(1, 1, 0)` and `(0, 1, 1)` witnessing
`IsNonzeroIDCMMatrix` on nontrivial `Fin` types. -/
def idcmWitnessMatrix : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun i k ↦ if i = 0 then (if k = 2 then 0 else 1) else (if k = 0 then 0 else 1)

/-- Entrywise evaluation of `Matrix.idcmWitnessMatrix`. -/
@[simp, grind =] lemma idcmWitnessMatrix_def (i : Fin 2) (k : Fin 3) :
    idcmWitnessMatrix i k =
      if i = 0 then (if k = 2 then 0 else 1) else (if k = 0 then 0 else 1) := rfl

/-- `Matrix.idcmWitnessMatrix` is a concrete nonzero IDCM matrix over `ZMod 2`. -/
theorem isNonzeroIDCMMatrix_idcmWitnessMatrix : IsNonzeroIDCMMatrix idcmWitnessMatrix := by
  rw [isNonzeroIDCMMatrix_iff, isIDCMMatrix_iff_rows]
  refine ⟨⟨fun i₁ i₂ h ↦ ?_, fun i k h ↦ ?_⟩, fun i h ↦ ?_⟩
  · fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd (congrFun h 0) (by decide)
  · fin_cases i <;> fin_cases k <;>
      first | exact absurd (congrFun h 0) (by decide) | exact absurd (congrFun h 1) (by decide)
            | exact absurd (congrFun h 2) (by decide)
  · fin_cases i <;>
      first | exact absurd (congrFun h 0) (by decide) | exact absurd (congrFun h 1) (by decide)

/-- Non-vacuity witness: there exists a `2 × 3` IDCM matrix over `ZMod 2`. -/
theorem exists_isIDCMMatrix_fin_two_three :
    ∃ M : Matrix (Fin 2) (Fin 3) (ZMod 2), IsIDCMMatrix M :=
  ⟨idcmWitnessMatrix, isNonzeroIDCMMatrix_idcmWitnessMatrix.isIDCMMatrix⟩

/-- Negative witness: the `2 × 2` identity matrix over `ZMod 2` is not an IDCM matrix. -/
theorem not_isIDCMMatrix_one_fin_two : ¬ IsIDCMMatrix (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  fun hinj ↦ Sum.inl_ne_inr (hinj (show dualCharMatrix (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (Sum.inl 0) = dualCharMatrix (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (Sum.inr 0) by ext k; rfl))

/-- Concrete `2 × 2` matrix with rows `(1, 1)` and `(0, 0)`, witnessing `IsIDCMMatrix` without
`IsNonzeroIDCMMatrix`. -/
def zeroRowIdcmWitnessMatrix : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Entrywise evaluation of `Matrix.zeroRowIdcmWitnessMatrix`. -/
@[simp, grind =] lemma zeroRowIdcmWitnessMatrix_def (i j : Fin 2) :
    zeroRowIdcmWitnessMatrix i j = if i = 0 then 1 else 0 := rfl

/-- `zeroRowIdcmWitnessMatrix` separates `IsIDCMMatrix` from `IsNonzeroIDCMMatrix`. -/
theorem isIDCMMatrix_and_not_isNonzeroIDCMMatrix_zeroRowIdcmWitnessMatrix :
    IsIDCMMatrix zeroRowIdcmWitnessMatrix ∧ ¬ IsNonzeroIDCMMatrix zeroRowIdcmWitnessMatrix := by
  refine ⟨(isIDCMMatrix_iff_rows).mpr ⟨fun i₁ i₂ h ↦ ?_, fun i k h ↦ ?_⟩,
    fun h ↦ h.2 1 (funext fun _ ↦ by simp)⟩
  · fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd (congrFun h 0) (by decide)
  · fin_cases i <;> fin_cases k <;>
      first | exact absurd (congrFun h 0) (by decide) | exact absurd (congrFun h 1) (by decide)

/-- Concrete entry evaluations of `stdCharMatrix` and `dualCharMatrix` on `idcmWitnessMatrix`. -/
theorem stdCharMatrix_and_dualCharMatrix_witness :
    stdCharMatrix idcmWitnessMatrix 0 (Sum.inr 0) = 1 ∧
      dualCharMatrix idcmWitnessMatrix (Sum.inr 1) 1 = 1 := by simp
end DCMWitnesses
end Matrix

namespace PreAbstractSimplicialComplex
section ColorabilityAndPartitionWitnesses
open AbstractSimplicialComplex (simplexBoundaryUniv)
open TopologicalSpace (cp2StdCharMap)

/-- Positive witness: the boundary of the `2`-simplex on `Fin 3` is `2`-toric-colorable. -/
theorem isToricColorable_simplexBoundaryUniv_fin_three :
    IsToricColorable (simplexBoundaryUniv (Fin 3)).toPreAbstractSimplicialComplex 2 :=
  ⟨cp2StdCharMap, TopologicalSpace.isUnimodularlySplit_cp2StdCharMap⟩

/-- Positive witness: the boundary of the `2`-simplex on `Fin 3` is mod-$2$ `2`-colorable. -/
theorem isMod2Colorable_simplexBoundaryUniv_fin_three :
    IsMod2Colorable (simplexBoundaryUniv (Fin 3)).toPreAbstractSimplicialComplex 2 :=
  isToricColorable_simplexBoundaryUniv_fin_three.isMod2Colorable

/-- Negative witness: the boundary of the `2`-simplex on `Fin 3` is not mod-$2$ `1`-colorable. -/
theorem not_isMod2Colorable_simplexBoundaryUniv_fin_three_one :
    ¬ IsMod2Colorable (simplexBoundaryUniv (Fin 3)).toPreAbstractSimplicialComplex 1 := by
  intro h
  have hmem :
      ({0, 1} : Finset (Fin 3)) ∈ (simplexBoundaryUniv (Fin 3)).toPreAbstractSimplicialComplex := by
    change ({0, 1} : Finset (Fin 3)) ∈ simplexBoundaryUniv (Fin 3)
    rw [AbstractSimplicialComplex.mem_simplexBoundaryUniv_iff]
    refine ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hu ↦ ?_⟩⟩
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hu.symm ▸ Finset.mem_univ 2; simp at h2
  have hle := h.card_le hmem; simp at hle

/-- Negative witness: the boundary of the `2`-simplex on `Fin 3` is not `1`-toric-colorable. -/
theorem not_isToricColorable_simplexBoundaryUniv_fin_three_one :
    ¬ IsToricColorable (simplexBoundaryUniv (Fin 3)).toPreAbstractSimplicialComplex 1 :=
  fun h ↦ not_isMod2Colorable_simplexBoundaryUniv_fin_three_one h.isMod2Colorable

/-- Positive witness: `{Finset.univ}` is an optimal partition for the standard $\mathbb{C}P^2$
characteristic map on the `2`-simplex boundary. -/
theorem isOptimalPartition_cp2StdCharMap_univ :
    IsOptimalPartition (simplexBoundaryUniv (Fin 3)).toPreAbstractSimplicialComplex
      cp2StdCharMap {Finset.univ} := by
  refine ⟨by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _, fun σ hσ ↦ ?_,
    fun v _ ↦ ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ v⟩,
    fun _ _ v _ ↦ (simplexBoundaryUniv (Fin 3)).singleton_mem v, fun σ hσ ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hσ, PreAbstractSimplicialComplex.isMinimalNonFace_iff]
    exact AbstractSimplicialComplex.isMinimalNonFace_iff.mp
      (AbstractSimplicialComplex.isMinimalNonFace_simplexBoundaryUniv_fin_three_iff.mpr rfl)
  · rw [Finset.mem_singleton.mp hσ]; ext j
    rw [Finset.sum_apply, Fin.sum_univ_three, Pi.zero_apply]
    fin_cases j <;> simp [Pi.classicalSingle_eq_single]

/-- Positive witness: `{Finset.univ}` is a weakly optimal partition for the mod-$2$ reduction of
`cp2StdCharMap` on the `2`-simplex boundary. -/
theorem isWeaklyOptimalPartition_cp2StdCharMap_modTwo_univ :
    IsWeaklyOptimalPartition (simplexBoundaryUniv (Fin 3)).toPreAbstractSimplicialComplex
      cp2StdCharMap.modTwoReduction {Finset.univ} :=
  isOptimalPartition_cp2StdCharMap_univ.isWeaklyOptimalPartition

/-- Negative witness: the empty family is not an optimal partition for `cp2StdCharMap` on the
`2`-simplex boundary. -/
theorem not_isOptimalPartition_cp2StdCharMap_empty :
    ¬ IsOptimalPartition (simplexBoundaryUniv (Fin 3)).toPreAbstractSimplicialComplex
      cp2StdCharMap ∅ :=
  fun h ↦ let ⟨σ, hσ, _⟩ := h.2.2.1 0 ((simplexBoundaryUniv (Fin 3)).singleton_mem 0)
    Finset.notMem_empty σ hσ

/-- Negative witness: the empty family is not a weakly optimal partition for the mod-$2$
reduction of `cp2StdCharMap` on the `2`-simplex boundary. -/
theorem not_isWeaklyOptimalPartition_cp2StdCharMap_modTwo_empty :
    ¬ IsWeaklyOptimalPartition (simplexBoundaryUniv (Fin 3)).toPreAbstractSimplicialComplex
      cp2StdCharMap.modTwoReduction ∅ :=
  fun h ↦ let ⟨σ, hσ, _⟩ := h.2.2.1 0 ((simplexBoundaryUniv (Fin 3)).singleton_mem 0)
    Finset.notMem_empty σ hσ

/-- Negative witness: the zero map is not D--J equivalent to `cp2StdCharMap`. -/
theorem not_isDJEquiv_zero_cp2StdCharMap :
    ¬ LinearMap.IsDJEquiv (0 : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)) cp2StdCharMap := by
  rintro ⟨g, hg⟩
  have h0 := LinearMap.congr_fun hg (Pi.classicalSingle 0 1)
  have h00 := congrFun h0 0
  simp [Pi.classicalSingle_eq_same] at h00
end ColorabilityAndPartitionWitnesses
end PreAbstractSimplicialComplex
