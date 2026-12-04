module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BerkovichAnalytification
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ProjOkaCoherence
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.Homology.EulerCharacteristic.Basic

import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Algebra.Homology.EulerCharacteristic.Finite
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Valuation Length and Torsion Euler Characteristic over Valuation Domains

Over the valuation ring `R = NormedField.valuationSubring K` of a nonarchimedean normed field `K`:
1. Every finitely presented `R`-torsion module `M` admits a square free resolution
   `0 → R^n →_A R^n →_π M → 0` (`nonempty_squareFreeResolution`).
2. `valLength K M := -Real.log ‖((LinearMap.det A : R) : K)‖` is independent of the chosen
   square free resolution (via Schanuel's lemma and `‖det U‖ = 1` for `U ∈ GL_k(R)`),
   non-negative, additive on short exact sequences (via the horseshoe lemma), and satisfies
   `valLength K (R ⧸ Ideal.span {r}) = -Real.log ‖(r : K)‖`.
3. For bounded cochain complexes `P` of `R`-modules with finitely presented `R`-torsion cohomology,
   `valEulerChar K a b P` is quasi-isomorphism invariant, additive on short exact sequences of
   complexes, equals the alternating sum of `valLength K (P.X i)` when every `P.X i` is f.p.
   torsion, and satisfies `valEulerChar K a b (P / r P) = (-Real.log ‖(r : K)‖) * χ(P ⊗_R K)`
   when `P` consists of finite free `R`-modules.
-/

public section

open CategoryTheory Limits HomologicalComplex Matrix

universe u v w

namespace AlgebraicGeometry.ValLength

section Torsion

/-- An `R`-module `M` is uniformly `R`-torsion if some nonzero element `r : R` annihilates `M`. -/
def IsTorsion (R : Type u) (M : Type v) [CommRing R] [AddCommMonoid M] [Module R M] : Prop :=
  ∃ r : R, r ≠ 0 ∧ ∀ m : M, r • m = 0

lemma isTorsion_iff (R : Type u) (M : Type v) [CommRing R] [AddCommMonoid M] [Module R M] :
    IsTorsion R M ↔ ∃ r : R, r ≠ 0 ∧ ∀ m : M, r • m = 0 := Iff.rfl

@[simp]
lemma isTorsion_subsingleton {R : Type u} {M : Type v} [CommRing R] [Nontrivial R]
    [AddCommMonoid M] [Module R M] [Subsingleton M] : IsTorsion R M :=
  ⟨1, one_ne_zero, fun _ ↦ Subsingleton.elim _ _⟩

lemma isTorsion_of_linearEquiv {R : Type u} {M : Type v} {N : Type w} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (hM : IsTorsion R M) : IsTorsion R N := by
  obtain ⟨r, hr0, hr⟩ := hM
  refine ⟨r, hr0, fun n ↦ ?_⟩
  have h1 : r • e.symm n = 0 := hr (e.symm n)
  simpa using congrArg e h1

lemma isTorsion_of_injective {R : Type u} {M : Type v} {N : Type w} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) (hN : IsTorsion R N) : IsTorsion R M := by
  obtain ⟨r, hr0, hr⟩ := hN
  exact ⟨r, hr0, fun m ↦ hf (by rw [map_smul, hr (f m), map_zero])⟩

lemma isTorsion_of_surjective {R : Type u} {M : Type v} {N : Type w} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (hM : IsTorsion R M) : IsTorsion R N := by
  obtain ⟨r, hr0, hr⟩ := hM
  refine ⟨r, hr0, fun n ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hf n
  rw [← map_smul, hr m, map_zero]

lemma isTorsion_of_exact {R : Type u} {M₁ M₂ M₃ : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hfg : LinearMap.range f = LinearMap.ker g)
    (h₁ : IsTorsion R M₁) (h₃ : IsTorsion R M₃) : IsTorsion R M₂ := by
  obtain ⟨r₁, hr₁0, hr₁⟩ := h₁
  obtain ⟨r₃, hr₃0, hr₃⟩ := h₃
  refine ⟨r₁ * r₃, mul_ne_zero hr₁0 hr₃0, fun m ↦ ?_⟩
  have hgm : g (r₃ • m) = 0 := by rw [map_smul, hr₃ (g m)]
  have hm1 : r₃ • m ∈ LinearMap.range f := hfg ▸ LinearMap.mem_ker.mpr hgm
  obtain ⟨x, hx⟩ := hm1
  rw [mul_smul, ← hx, ← map_smul, hr₁ x, map_zero]

lemma isTorsion_quotient_span_singleton {R : Type u} [CommRing R] {r : R} (hr0 : r ≠ 0) :
    IsTorsion R (R ⧸ Ideal.span {r}) :=
  ⟨r, hr0, fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {r}) (r * a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right r a)⟩

lemma isTorsion_pi {R : Type u} {ι : Type*} [CommRing R] [IsDomain R] [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, IsTorsion R (M i)) : IsTorsion R (∀ i, M i) := by
  classical
  cases nonempty_fintype ι
  choose r hr0 hr using hM
  refine ⟨∏ i : ι, r i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr0 i, fun x ↦ ?_⟩
  ext i
  rw [Pi.smul_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul, hr i (x i),
    smul_zero]
  rfl

end Torsion

section SquareFreeResolution

/-- A square free resolution `0 → R^n →_A R^n →_π M → 0` of an `R`-module `M`. -/
structure SquareFreeResolution (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M]
    [Module R M] where
  /-- Rank of the free modules in the square resolution. -/
  rank : ℕ
  /-- Presentation matrix `R^n → R^n`. -/
  A : (Fin rank → R) →ₗ[R] (Fin rank → R)
  /-- Surjective presentation map `R^n ↠ M`. -/
  π : (Fin rank → R) →ₗ[R] M
  inj : Function.Injective A
  surj : Function.Surjective π
  exact : LinearMap.range A = LinearMap.ker π

lemma det_ne_zero_of_isTorsion {R : Type u} {M : Type v} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] (res : SquareFreeResolution R M) (hM : IsTorsion R M) :
    LinearMap.det res.A ≠ 0 := by
  obtain ⟨r, hr0, hr⟩ := hM
  have hmem : ∀ x : Fin res.rank → R, r • x ∈ LinearMap.range res.A := fun x ↦ by
    rw [res.exact, LinearMap.mem_ker, map_smul, hr]
  choose g hg using hmem
  let G : (Fin res.rank → R) →ₗ[R] (Fin res.rank → R) :=
    { toFun := g
      map_add' := fun x y ↦ res.inj (by
        rw [map_add, hg, hg, hg, smul_add])
      map_smul' := fun c x ↦ res.inj (by
        rw [map_smul, hg, hg, smul_comm]; rfl) }
  have hcomp : res.A.comp G = r • LinearMap.id := by
    apply LinearMap.ext
    intro x
    ext i
    exact congrFun (hg x) i
  have hdet := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one,
    Module.finrank_fin_fun] at hdet
  intro h0
  rw [h0, zero_mul] at hdet
  exact pow_ne_zero res.rank hr0 hdet.symm

lemma nonempty_squareFreeResolution {R : Type u} {M : Type v} [CommRing R] [IsDomain R]
    [ValuationRing R] [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    (hM : IsTorsion R M) : Nonempty (SquareFreeResolution R M) := by
  obtain ⟨n, K, e, hKfg⟩ := Module.FinitePresentation.exists_fin R M
  have _ : Module.Finite R K := Module.Finite.iff_fg.mpr hKfg
  have _ : Module.IsTorsionFree R K := inferInstance
  have _ : Module.Free R K := ValuationRing.free_of_finite_of_isTorsionFree
  let b := Module.Free.chooseBasis R K
  let m := Module.finrank R K
  let b' : Module.Basis (Fin m) R K :=
    b.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm)
  let eK : (Fin m → R) ≃ₗ[R] K :=
    (Finsupp.linearEquivFunOnFinite R R (Fin m)).symm ≪≫ₗ b'.repr.symm
  let inc : (Fin m → R) →ₗ[R] (Fin n → R) := K.subtype.comp eK.toLinearMap
  have hinc_inj : Function.Injective inc := K.subtype_injective.comp eK.injective
  have hmn : m ≤ n := by
    have hcard := LinearIndependent.fintype_card_le_finrank
      ((Pi.basisFun R (Fin m)).linearIndependent.map' inc (LinearMap.ker_eq_bot.mpr hinc_inj))
    simpa [Module.finrank_fin_fun] using hcard
  obtain ⟨r, hr0, hr⟩ := hM
  have hr_mem : ∀ x : Fin n → R, r • x ∈ K := fun x ↦ by
    have hx : r • (K.mkQ x) = 0 := by
      have hrx : r • e.symm (K.mkQ x) = 0 := hr (e.symm (K.mkQ x))
      rw [← map_smul] at hrx
      exact e.symm.injective (by simpa using hrx)
    have hx' : K.mkQ (r • x) = 0 := by rwa [map_smul]
    exact (Submodule.Quotient.mk_eq_zero K).mp hx'
  let mulR : (Fin n → R) →ₗ[R] K :=
    { toFun := fun x ↦ ⟨r • x, hr_mem x⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add r x y)
      map_smul' := fun c x ↦ Subtype.ext (smul_comm r c x) }
  have hmul_inj : Function.Injective mulR := by
    intro x y hxy
    have h1 : r • x = r • y := congrArg Subtype.val hxy
    ext i
    exact mul_left_cancel₀ hr0 (congrFun h1 i)
  have hnm : n ≤ m := by
    let g : (Fin n → R) →ₗ[R] (Fin m → R) := eK.symm.toLinearMap.comp mulR
    have hginj : Function.Injective g := eK.symm.injective.comp hmul_inj
    have hcard := LinearIndependent.fintype_card_le_finrank
      ((Pi.basisFun R (Fin n)).linearIndependent.map' g (LinearMap.ker_eq_bot.mpr hginj))
    simpa [Module.finrank_fin_fun] using hcard
  have hrank : m = n := le_antisymm hmn hnm
  let eCast : (Fin n → R) ≃ₗ[R] (Fin m → R) :=
    LinearEquiv.piCongrLeft R (fun _ ↦ R) (Fin.castOrderIso hrank.symm).toEquiv
  let eK' : (Fin n → R) ≃ₗ[R] K := eCast.trans eK
  let A : (Fin n → R) →ₗ[R] (Fin n → R) := K.subtype.comp eK'.toLinearMap
  have hA_inj : Function.Injective A := K.subtype_injective.comp eK'.injective
  let π : (Fin n → R) →ₗ[R] M := e.symm.toLinearMap.comp K.mkQ
  refine ⟨⟨n, A, π, hA_inj, e.symm.surjective.comp K.mkQ_surjective, ?_⟩⟩
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, π, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, A]
  constructor
  · rintro ⟨y, rfl⟩
    have h0 : K.mkQ (eK' y : Fin n → R) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr (eK' y).2
    change e.symm (K.mkQ (eK' y : Fin n → R)) = 0
    rw [h0, map_zero]
  · intro hx
    have hx0 : K.mkQ x = 0 := e.symm.injective (by simpa using hx)
    have hxK : x ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hx0
    exact ⟨eK'.symm ⟨x, hxK⟩, by simp⟩

private lemma sumArrow_inl {R : Type u} [CommRing R] {m n : ℕ} (j : Fin m) :
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R) (Pi.single (Sum.inl j) 1) =
      (Pi.single j 1, 0) := by
  ext i <;> simp [Pi.single_apply]

private lemma sumArrow_inr {R : Type u} [CommRing R] {m n : ℕ} (j : Fin n) :
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R) (Pi.single (Sum.inr j) 1) =
      (0, Pi.single j 1) := by
  ext i <;> simp [Pi.single_apply]

private lemma sumArrow_symm_inl {R : Type u} [CommRing R] {m n : ℕ}
    (p : (Fin m → R) × (Fin n → R)) (i : Fin m) :
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R).symm p (Sum.inl i) = p.1 i := rfl

private lemma sumArrow_symm_inr {R : Type u} [CommRing R] {m n : ℕ}
    (p : (Fin m → R) × (Fin n → R)) (i : Fin n) :
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R).symm p (Sum.inr i) = p.2 i := rfl

private lemma det_blockUpper {R : Type u} [CommRing R] {m n : ℕ}
    (A₁₁ : (Fin m → R) →ₗ[R] (Fin m → R))
    (A₁₂ : (Fin n → R) →ₗ[R] (Fin m → R))
    (A₂₂ : (Fin n → R) →ₗ[R] (Fin n → R)) :
    LinearMap.det
      ({ toFun := fun p : (Fin m → R) × (Fin n → R) ↦
           (A₁₁ p.1 + A₁₂ p.2, A₂₂ p.2)
         map_add' := fun p q ↦ Prod.ext
           (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
           (map_add A₂₂ p.2 q.2)
         map_smul' := fun c p ↦ Prod.ext
           (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add])
           (map_smul A₂₂ c p.2) } :
        (Fin m → R) × (Fin n → R) →ₗ[R] (Fin m → R) × (Fin n → R)) =
      LinearMap.det A₁₁ * LinearMap.det A₂₂ := by
  let b₁ := Pi.basisFun R (Fin m)
  let b₂ := Pi.basisFun R (Fin n)
  let eSum : (Fin m ⊕ Fin n → R) ≃ₗ[R] (Fin m → R) × (Fin n → R) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R
  let bS : Module.Basis (Fin m ⊕ Fin n) R ((Fin m → R) × (Fin n → R)) :=
    (Pi.basisFun R (Fin m ⊕ Fin n)).map eSum
  let T : (Fin m → R) × (Fin n → R) →ₗ[R] (Fin m → R) × (Fin n → R) :=
    { toFun := fun p ↦ (A₁₁ p.1 + A₁₂ p.2, A₂₂ p.2)
      map_add' := fun p q ↦ Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
        (map_add A₂₂ p.2 q.2)
      map_smul' := fun c p ↦ Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add])
        (map_smul A₂₂ c p.2) }
  change LinearMap.det T = _
  rw [← LinearMap.det_toMatrix bS T]
  let M₁₁ := LinearMap.toMatrix b₁ b₁ A₁₁
  let M₁₂ := LinearMap.toMatrix b₂ b₁ A₁₂
  let M₂₂ := LinearMap.toMatrix b₂ b₂ A₂₂
  have hmat : LinearMap.toMatrix bS bS T = Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, bS, T, M₁₁, M₁₂, M₂₂, eSum,
        sumArrow_inl, sumArrow_inr, b₁, b₂]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix b₁ A₁₁,
    LinearMap.det_toMatrix b₂ A₂₂]

private lemma det_blockLower {R : Type u} [CommRing R] {m n : ℕ}
    (A₁₁ : (Fin m → R) →ₗ[R] (Fin m → R))
    (A₂₁ : (Fin m → R) →ₗ[R] (Fin n → R))
    (A₂₂ : (Fin n → R) →ₗ[R] (Fin n → R)) :
    LinearMap.det
      ({ toFun := fun p : (Fin m → R) × (Fin n → R) ↦
           (A₁₁ p.1, A₂₁ p.1 + A₂₂ p.2)
         map_add' := fun p q ↦ Prod.ext
           (map_add A₁₁ p.1 q.1)
           (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
         map_smul' := fun c p ↦ Prod.ext
           (map_smul A₁₁ c p.1)
           (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add]) } :
        (Fin m → R) × (Fin n → R) →ₗ[R] (Fin m → R) × (Fin n → R)) =
      LinearMap.det A₁₁ * LinearMap.det A₂₂ := by
  let b₁ := Pi.basisFun R (Fin m)
  let b₂ := Pi.basisFun R (Fin n)
  let eSum : (Fin m ⊕ Fin n → R) ≃ₗ[R] (Fin m → R) × (Fin n → R) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R
  let bS : Module.Basis (Fin m ⊕ Fin n) R ((Fin m → R) × (Fin n → R)) :=
    (Pi.basisFun R (Fin m ⊕ Fin n)).map eSum
  let T : (Fin m → R) × (Fin n → R) →ₗ[R] (Fin m → R) × (Fin n → R) :=
    { toFun := fun p ↦ (A₁₁ p.1, A₂₁ p.1 + A₂₂ p.2)
      map_add' := fun p q ↦ Prod.ext
        (map_add A₁₁ p.1 q.1)
        (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
      map_smul' := fun c p ↦ Prod.ext
        (map_smul A₁₁ c p.1)
        (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add]) }
  change LinearMap.det T = _
  rw [← LinearMap.det_toMatrix bS T]
  let M₁₁ := LinearMap.toMatrix b₁ b₁ A₁₁
  let M₂₁ := LinearMap.toMatrix b₁ b₂ A₂₁
  let M₂₂ := LinearMap.toMatrix b₂ b₂ A₂₂
  have hmat : LinearMap.toMatrix bS bS T = Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, bS, T, M₁₁, M₂₁, M₂₂, eSum,
        sumArrow_inl, sumArrow_inr, b₁, b₂]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, LinearMap.det_toMatrix b₁ A₁₁,
    LinearMap.det_toMatrix b₂ A₂₂]

/-- Schanuel's lemma for determinants: any two square free resolutions of `M` have associated
determinants in `R`. -/
theorem exists_unit_mul_det_eq {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (r₁ r₂ : SquareFreeResolution R M) :
    ∃ u : Rˣ, LinearMap.det r₁.A = LinearMap.det r₂.A * u := by
  classical
  let P₁ := Fin r₁.rank → R
  let P₂ := Fin r₂.rank → R
  let S := P₁ × P₂
  let b₁ := Pi.basisFun R (Fin r₁.rank)
  let b₂ := Pi.basisFun R (Fin r₂.rank)
  have hlift₁ : ∀ i : Fin r₁.rank, ∃ y : P₂, r₂.π y = r₁.π (b₁ i) :=
    fun i ↦ r₂.surj (r₁.π (b₁ i))
  choose v₁ hv₁ using hlift₁
  let f : P₁ →ₗ[R] P₂ := b₁.constr R v₁
  have hf : ∀ x : P₁, r₂.π (f x) = r₁.π x := fun x ↦ by
    rw [← b₁.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [f, map_sum, map_smul, Module.Basis.constr_basis, hv₁]
  have hlift₂ : ∀ j : Fin r₂.rank, ∃ x : P₁, r₁.π x = r₂.π (b₂ j) :=
    fun j ↦ r₁.surj (r₂.π (b₂ j))
  choose v₂ hv₂ using hlift₂
  let g : P₂ →ₗ[R] P₁ := b₂.constr R v₂
  have hg : ∀ y : P₂, r₁.π (g y) = r₂.π y := fun y ↦ by
    rw [← b₂.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [g, map_sum, map_smul, Module.Basis.constr_basis, hv₂]
  let θ₁ : S →ₗ[R] S :=
    { toFun := fun p ↦ (r₁.A p.1 + g p.2, p.2)
      map_add' := fun p q ↦ Prod.ext
        (by
          change r₁.A (p.1 + q.1) + g (p.2 + q.2) = (r₁.A p.1 + g p.2) + (r₁.A q.1 + g q.2)
          rw [map_add, map_add]
          abel) rfl
      map_smul' := fun c p ↦ Prod.ext
        (by
          change r₁.A (c • p.1) + g (c • p.2) = c • (r₁.A p.1 + g p.2)
          rw [map_smul, map_smul, smul_add]) rfl }
  let θ₂ : S →ₗ[R] S :=
    { toFun := fun p ↦ (p.1, f p.1 + r₂.A p.2)
      map_add' := fun p q ↦ Prod.ext rfl
        (by
          change f (p.1 + q.1) + r₂.A (p.2 + q.2) = (f p.1 + r₂.A p.2) + (f q.1 + r₂.A q.2)
          rw [map_add, map_add]
          abel)
      map_smul' := fun c p ↦ Prod.ext rfl
        (by
          change f (c • p.1) + r₂.A (c • p.2) = c • (f p.1 + r₂.A p.2)
          rw [map_smul, map_smul, smul_add]) }
  let Δ : S →ₗ[R] M :=
    r₁.π.comp (LinearMap.fst R P₁ P₂) - r₂.π.comp (LinearMap.snd R P₁ P₂)
  have hθ₁_inj : Function.Injective θ₁ := by
    intro p q hpq
    have hpq' : (r₁.A p.1 + g p.2, p.2) = (r₁.A q.1 + g q.2, q.2) := hpq
    have h2 : p.2 = q.2 := (Prod.mk.inj hpq').2
    have h1 : r₁.A p.1 + g p.2 = r₁.A q.1 + g q.2 := (Prod.mk.inj hpq').1
    rw [h2, add_right_cancel_iff] at h1
    exact Prod.ext (r₁.inj h1) h2
  have hθ₂_inj : Function.Injective θ₂ := by
    intro p q hpq
    have hpq' : (p.1, f p.1 + r₂.A p.2) = (q.1, f q.1 + r₂.A q.2) := hpq
    have h1 : p.1 = q.1 := (Prod.mk.inj hpq').1
    have h2 : f p.1 + r₂.A p.2 = f q.1 + r₂.A q.2 := (Prod.mk.inj hpq').2
    rw [h1, add_left_cancel_iff] at h2
    exact Prod.ext h1 (r₂.inj h2)
  have hrange₁ : LinearMap.range θ₁ = LinearMap.ker Δ := by
    ext ⟨x₁, x₂⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Δ, LinearMap.sub_apply,
      LinearMap.comp_apply, sub_eq_zero]
    constructor
    · rintro ⟨⟨y₁, y₂⟩, h⟩
      have h' : (r₁.A y₁ + g y₂, y₂) = (x₁, x₂) := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      have hA : r₁.π (r₁.A y₁) = 0 := by
        rw [← LinearMap.mem_ker, ← r₁.exact]
        exact LinearMap.mem_range_self r₁.A y₁
      change r₁.π (r₁.A y₁ + g y₂) = r₂.π y₂
      rw [map_add, hA, zero_add, hg]
    · intro h
      have h' : r₁.π x₁ = r₂.π x₂ := h
      have hx : x₁ - g x₂ ∈ LinearMap.ker r₁.π := by
        rw [LinearMap.mem_ker, map_sub, hg, h', sub_self]
      rw [← r₁.exact] at hx
      obtain ⟨y₁, hy₁⟩ := hx
      exact ⟨(y₁, x₂), Prod.ext (by simp [θ₁, hy₁]) rfl⟩
  have hrange₂ : LinearMap.range θ₂ = LinearMap.ker Δ := by
    ext ⟨x₁, x₂⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Δ, LinearMap.sub_apply,
      LinearMap.comp_apply, sub_eq_zero]
    constructor
    · rintro ⟨⟨y₁, y₂⟩, h⟩
      have h' : (y₁, f y₁ + r₂.A y₂) = (x₁, x₂) := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      have hB : r₂.π (r₂.A y₂) = 0 := by
        rw [← LinearMap.mem_ker, ← r₂.exact]
        exact LinearMap.mem_range_self r₂.A y₂
      change r₁.π y₁ = r₂.π (f y₁ + r₂.A y₂)
      rw [map_add, hB, add_zero, hf]
    · intro h
      have h' : r₁.π x₁ = r₂.π x₂ := h
      have hx : x₂ - f x₁ ∈ LinearMap.ker r₂.π := by
        rw [LinearMap.mem_ker, map_sub, hf, h', sub_self]
      rw [← r₂.exact] at hx
      obtain ⟨y₂, hy₂⟩ := hx
      exact ⟨(x₁, y₂), Prod.ext rfl (by simp [θ₂, hy₂])⟩
  let e₁ : S ≃ₗ[R] LinearMap.ker Δ :=
    (LinearEquiv.ofInjective θ₁ hθ₁_inj).trans (LinearEquiv.ofEq _ _ hrange₁)
  let e₂ : S ≃ₗ[R] LinearMap.ker Δ :=
    (LinearEquiv.ofInjective θ₂ hθ₂_inj).trans (LinearEquiv.ofEq _ _ hrange₂)
  let U : S ≃ₗ[R] S := e₁.trans e₂.symm
  have hcomp : θ₁ = θ₂.comp U.toLinearMap := by
    apply LinearMap.ext
    intro p
    change (e₁ p : S) = (e₂ (e₂.symm (e₁ p)) : S)
    rw [e₂.apply_symm_apply]
  have hdet_comp := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp] at hdet_comp
  have hdet₁ : LinearMap.det θ₁ = LinearMap.det r₁.A := by
    have hθ : θ₁ =
        { toFun := fun p : P₁ × P₂ ↦
            (r₁.A p.1 + g p.2, (LinearMap.id : P₂ →ₗ[R] P₂) p.2)
          map_add' := θ₁.map_add'
          map_smul' := θ₁.map_smul' } := rfl
    rw [hθ, det_blockUpper r₁.A g (LinearMap.id : P₂ →ₗ[R] P₂),
      LinearMap.det_id, mul_one]
  have hdet₂ : LinearMap.det θ₂ = LinearMap.det r₂.A := by
    have hθ : θ₂ =
        { toFun := fun p : P₁ × P₂ ↦
            ((LinearMap.id : P₁ →ₗ[R] P₁) p.1, f p.1 + r₂.A p.2)
          map_add' := θ₂.map_add'
          map_smul' := θ₂.map_smul' } := rfl
    rw [hθ, det_blockLower (LinearMap.id : P₁ →ₗ[R] P₁) f r₂.A,
      LinearMap.det_id, one_mul]
  have hu : IsUnit (LinearMap.det U.toLinearMap) := isUnit_iff_exists_inv.mpr
    ⟨LinearMap.det U.symm.toLinearMap, by
      rw [← LinearMap.det_comp, show U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id by
        apply LinearMap.ext; intro x; simp, LinearMap.det_id]⟩
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨u, ?_⟩
  rw [← hdet₁, ← hdet₂, hdet_comp, hu_eq]

end SquareFreeResolution

section ValLengthDef

/-- The **valuation length** of a finitely presented `R`-torsion module `M` over
`R = NormedField.valuationSubring K`: `-Real.log ‖((LinearMap.det A : R) : K)‖` for any
square free resolution `0 → R^n →_A R^n → M → 0`. -/
noncomputable def valLength (K : Type u) [NormedField K] [IsUltrametricDist K]
    (M : Type v) [AddCommGroup M] [Module (NormedField.valuationSubring K) M]
    (hfp : Module.FinitePresentation (NormedField.valuationSubring K) M)
    (hM : IsTorsion (NormedField.valuationSubring K) M) : ℝ :=
  -Real.log ‖(((LinearMap.det (nonempty_squareFreeResolution hM).some.A :
    NormedField.valuationSubring K)) : K)‖

lemma norm_unit_valuationSubring {K : Type u} [NormedField K] [IsUltrametricDist K]
    (u : (NormedField.valuationSubring K)ˣ) :
    ‖((u : NormedField.valuationSubring K) : K)‖ = 1 := by
  have h1 : ‖((u : NormedField.valuationSubring K) : K)‖ ≤ 1 :=
    NormedField.mem_valuationSubring_iff.mp (u : NormedField.valuationSubring K).2
  have h2 : ‖(((u⁻¹ : (NormedField.valuationSubring K)ˣ) :
      NormedField.valuationSubring K) : K)‖ ≤ 1 :=
    NormedField.mem_valuationSubring_iff.mp
      ((u⁻¹ : (NormedField.valuationSubring K)ˣ) : NormedField.valuationSubring K).2
  have hmul : ((u : NormedField.valuationSubring K) : K) *
      (((u⁻¹ : (NormedField.valuationSubring K)ˣ) :
        NormedField.valuationSubring K) : K) = 1 := by
    exact_mod_cast Units.mul_inv u
  have h3 : (1 : ℝ) ≤ ‖((u : NormedField.valuationSubring K) : K)‖ := by
    calc (1 : ℝ) = ‖(1 : K)‖ := norm_one.symm
      _ = ‖((u : NormedField.valuationSubring K) : K) *
            (((u⁻¹ : (NormedField.valuationSubring K)ˣ) :
              NormedField.valuationSubring K) : K)‖ := by rw [hmul]
      _ = ‖((u : NormedField.valuationSubring K) : K)‖ *
            ‖(((u⁻¹ : (NormedField.valuationSubring K)ˣ) :
              NormedField.valuationSubring K) : K)‖ := norm_mul _ _
      _ ≤ ‖((u : NormedField.valuationSubring K) : K)‖ * 1 :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖((u : NormedField.valuationSubring K) : K)‖ := mul_one _
  exact le_antisymm h1 h3

theorem valLength_eq_neg_log_det (K : Type u) [NormedField K] [IsUltrametricDist K]
    {M : Type v} [AddCommGroup M] [Module (NormedField.valuationSubring K) M]
    {hfp : Module.FinitePresentation (NormedField.valuationSubring K) M}
    {hM : IsTorsion (NormedField.valuationSubring K) M}
    (res : SquareFreeResolution (NormedField.valuationSubring K) M) :
    valLength K M hfp hM = -Real.log ‖((LinearMap.det res.A :
      NormedField.valuationSubring K) : K)‖ := by
  rw [valLength]
  obtain ⟨u, hu⟩ := exists_unit_mul_det_eq (nonempty_squareFreeResolution hM).some res
  have hnorm : ‖((LinearMap.det (nonempty_squareFreeResolution hM).some.A :
      NormedField.valuationSubring K) : K)‖ =
      ‖((LinearMap.det res.A : NormedField.valuationSubring K) : K)‖ := by
    have huK : ((LinearMap.det (nonempty_squareFreeResolution hM).some.A :
        NormedField.valuationSubring K) : K) =
        ((LinearMap.det res.A : NormedField.valuationSubring K) : K) *
        ((u : NormedField.valuationSubring K) : K) := by
      exact_mod_cast hu
    rw [huK, norm_mul, norm_unit_valuationSubring, mul_one]
  rw [hnorm]

theorem valLength_nonneg (K : Type u) [NormedField K] [IsUltrametricDist K]
    (M : Type v) [AddCommGroup M] [Module (NormedField.valuationSubring K) M]
    (hfp : Module.FinitePresentation (NormedField.valuationSubring K) M)
    (hM : IsTorsion (NormedField.valuationSubring K) M) :
    0 ≤ valLength K M hfp hM := by
  let res := (nonempty_squareFreeResolution hM).some
  rw [valLength_eq_neg_log_det K res, neg_nonneg]
  have hne : ((LinearMap.det res.A : NormedField.valuationSubring K) : K) ≠ 0 :=
    Subtype.coe_ne_coe.mpr (det_ne_zero_of_isTorsion res hM)
  have hpos : 0 < ‖((LinearMap.det res.A : NormedField.valuationSubring K) : K)‖ :=
    norm_pos_iff.mpr hne
  have hle : ‖((LinearMap.det res.A : NormedField.valuationSubring K) : K)‖ ≤ 1 :=
    NormedField.mem_valuationSubring_iff.mp (LinearMap.det res.A).2
  exact Real.log_nonpos hpos.le hle

theorem valLength_eq_of_linearEquiv (K : Type u) [NormedField K] [IsUltrametricDist K]
    {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
    [Module (NormedField.valuationSubring K) M] [Module (NormedField.valuationSubring K) N]
    (e : M ≃ₗ[NormedField.valuationSubring K] N)
    (hfpM : Module.FinitePresentation (NormedField.valuationSubring K) M)
    (hfpN : Module.FinitePresentation (NormedField.valuationSubring K) N)
    (hM : IsTorsion (NormedField.valuationSubring K) M)
    (hN : IsTorsion (NormedField.valuationSubring K) N) :
    valLength K M hfpM hM = valLength K N hfpN hN := by
  let resM := (nonempty_squareFreeResolution hM).some
  let resN : SquareFreeResolution (NormedField.valuationSubring K) N :=
    { rank := resM.rank
      A := resM.A
      π := e.toLinearMap.comp resM.π
      inj := resM.inj
      surj := e.surjective.comp resM.surj
      exact := by
        ext x
        simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.coe_comp,
          LinearEquiv.coe_coe, Function.comp_apply, map_eq_zero_iff _ e.injective]
        exact SetLike.ext_iff.mp resM.exact x }
  rw [valLength_eq_neg_log_det K resM, valLength_eq_neg_log_det K resN]

@[simp]
theorem valLength_subsingleton (K : Type u) [NormedField K] [IsUltrametricDist K]
    (M : Type v) [AddCommGroup M] [Module (NormedField.valuationSubring K) M]
    [Subsingleton M]
    (hfp : Module.FinitePresentation (NormedField.valuationSubring K) M) :
    valLength K M hfp isTorsion_subsingleton = 0 := by
  let R := NormedField.valuationSubring K
  let res : SquareFreeResolution R M :=
    { rank := 0
      A := 0
      π := 0
      inj := fun x y _ ↦ Subsingleton.elim x y
      surj := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
      exact := by ext x; simp [Subsingleton.elim x 0] }
  rw [valLength_eq_neg_log_det K res]
  have hdet : LinearMap.det (0 : (Fin 0 → R) →ₗ[R] (Fin 0 → R)) = 1 := by
    rw [show (0 : (Fin 0 → R) →ₗ[R] (Fin 0 → R)) = LinearMap.id by
      apply LinearMap.ext; intro x; ext i; exact Fin.elim0 i, LinearMap.det_id]
  simp [res, hdet]

theorem valLength_quotient_span_singleton (K : Type u) [NormedField K] [IsUltrametricDist K]
    {r : NormedField.valuationSubring K} (hr0 : r ≠ 0) :
    let R := NormedField.valuationSubring K
    let hfp : Module.FinitePresentation R (R ⧸ Ideal.span {r}) :=
      Module.finitePresentation_of_surjective (Ideal.span {r}).mkQ
        (Ideal.span {r}).mkQ_surjective
        (by rw [Submodule.ker_mkQ]; exact Submodule.fg_span (Set.finite_singleton r))
    valLength K (R ⧸ Ideal.span {r}) hfp
      (isTorsion_quotient_span_singleton hr0) = -Real.log ‖(r : K)‖ := by
  let R := NormedField.valuationSubring K
  let e1 : (Fin 1 → R) ≃ₗ[R] R := LinearEquiv.funUnique (Fin 1) R R
  let A : (Fin 1 → R) →ₗ[R] (Fin 1 → R) := r • LinearMap.id
  let π : (Fin 1 → R) →ₗ[R] (R ⧸ Ideal.span {r}) :=
    (Ideal.span {r}).mkQ.comp e1.toLinearMap
  have hAinj : Function.Injective A := fun x y h ↦ by
    funext i
    have h' : r * x i = r * y i := congrFun h i
    exact mul_left_cancel₀ (M₀ := R) hr0 h'
  have hex : LinearMap.range A = LinearMap.ker π := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y 0, by simp [A, e1]⟩
    · rintro ⟨c, hc⟩
      refine ⟨fun _ ↦ c, ?_⟩
      funext i
      rw [Fin.eq_zero i]
      simpa [A, e1] using hc.symm
  let res : SquareFreeResolution R (R ⧸ Ideal.span {r}) :=
    { rank := 1, A := A, π := π, inj := hAinj,
      surj := (Ideal.span {r}).mkQ_surjective.comp e1.surjective, exact := hex }
  dsimp only
  rw [valLength_eq_neg_log_det K res]
  have hdet : LinearMap.det A = r := by
    simp [A, LinearMap.det_smul, LinearMap.det_id]
  rw [hdet]

/-- **Horseshoe Lemma additivity**: `valLength` is additive in short exact sequences of finitely
presented `R`-torsion modules. -/
theorem valLength_add_of_shortExact (K : Type u) [NormedField K] [IsUltrametricDist K]
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module (NormedField.valuationSubring K) M₁]
    [Module (NormedField.valuationSubring K) M₂]
    [Module (NormedField.valuationSubring K) M₃]
    (i : M₁ →ₗ[NormedField.valuationSubring K] M₂)
    (p : M₂ →ₗ[NormedField.valuationSubring K] M₃)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (hfp₁ : Module.FinitePresentation (NormedField.valuationSubring K) M₁)
    (hfp₂ : Module.FinitePresentation (NormedField.valuationSubring K) M₂)
    (hfp₃ : Module.FinitePresentation (NormedField.valuationSubring K) M₃)
    (h₁ : IsTorsion (NormedField.valuationSubring K) M₁)
    (h₂ : IsTorsion (NormedField.valuationSubring K) M₂)
    (h₃ : IsTorsion (NormedField.valuationSubring K) M₃) :
    valLength K M₂ hfp₂ h₂ = valLength K M₁ hfp₁ h₁ + valLength K M₃ hfp₃ h₃ := by
  classical
  let R := NormedField.valuationSubring K
  let r₁ := (nonempty_squareFreeResolution h₁).some
  let r₃ := (nonempty_squareFreeResolution h₃).some
  let P₁ := Fin r₁.rank → R
  let P₃ := Fin r₃.rank → R
  let b₁ := Pi.basisFun R (Fin r₁.rank)
  let b₃ := Pi.basisFun R (Fin r₃.rank)
  have hs_ex : ∀ j : Fin r₃.rank, ∃ m₂ : M₂, p m₂ = r₃.π (b₃ j) :=
    fun j ↦ hp (r₃.π (b₃ j))
  choose sv hsv using hs_ex
  let s : P₃ →ₗ[R] M₂ := b₃.constr R sv
  have hs : ∀ x : P₃, p (s x) = r₃.π x := fun x ↦ by
    rw [← b₃.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [s, map_sum, map_smul, Module.Basis.constr_basis, hsv]
  have hC_ex : ∀ j : Fin r₃.rank, ∃ x₁ : P₁, i (r₁.π x₁) = s (r₃.A (b₃ j)) := by
    intro j
    have hker : s (r₃.A (b₃ j)) ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, hs, ← LinearMap.mem_ker, ← r₃.exact]
      exact LinearMap.mem_range_self r₃.A (b₃ j)
    rw [← hex] at hker
    obtain ⟨m₁, hm₁⟩ := hker
    obtain ⟨x₁, hx₁⟩ := r₁.surj m₁
    exact ⟨x₁, by rw [hx₁, hm₁]⟩
  choose Cv hCv using hC_ex
  let C : P₃ →ₗ[R] P₁ := b₃.constr R Cv
  have hC : ∀ y : P₃, i (r₁.π (C y)) = s (r₃.A y) := fun y ↦ by
    rw [← b₃.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [C, map_sum, map_smul, Module.Basis.constr_basis, hCv]
  let eFin : (Fin (r₁.rank + r₃.rank) → R) ≃ₗ[R] P₁ × P₃ :=
    (LinearEquiv.piCongrLeft R (fun _ ↦ R) finSumFinEquiv).symm ≪≫ₗ
      (LinearEquiv.sumArrowLequivProdArrow (Fin r₁.rank) (Fin r₃.rank) R R)
  let A_prod : P₁ × P₃ →ₗ[R] P₁ × P₃ :=
    { toFun := fun q ↦ (r₁.A q.1 + (-C) q.2, r₃.A q.2)
      map_add' := fun x y ↦ Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
        (map_add r₃.A x.2 y.2)
      map_smul' := fun c x ↦ Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add])
        (map_smul r₃.A c x.2) }
  let π_prod : P₁ × P₃ →ₗ[R] M₂ :=
    i.comp r₁.π ∘ₗ LinearMap.fst R P₁ P₃ + s ∘ₗ LinearMap.snd R P₁ P₃
  have hA_inj : Function.Injective A_prod := by
    intro x y hxy
    have hxy' : (r₁.A x.1 + (-C) x.2, r₃.A x.2) = (r₁.A y.1 + (-C) y.2, r₃.A y.2) := hxy
    have h2 : r₃.A x.2 = r₃.A y.2 := (Prod.mk.inj hxy').2
    have hx2 : x.2 = y.2 := r₃.inj h2
    have h1 : r₁.A x.1 + (-C) x.2 = r₁.A y.1 + (-C) y.2 := (Prod.mk.inj hxy').1
    rw [hx2, add_right_cancel_iff] at h1
    exact Prod.ext (r₁.inj h1) hx2
  have hπ_surj : Function.Surjective π_prod := fun m₂ ↦ by
    obtain ⟨x₃, hx₃⟩ := r₃.surj (p m₂)
    have hker : m₂ - s x₃ ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, map_sub, hs, hx₃, sub_self]
    rw [← hex] at hker
    obtain ⟨m₁, hm₁⟩ := hker
    obtain ⟨x₁, hx₁⟩ := r₁.surj m₁
    refine ⟨(x₁, x₃), ?_⟩
    simp [π_prod, hx₁, hm₁]
  have hex_prod : LinearMap.range A_prod = LinearMap.ker π_prod := by
    ext ⟨x₁, x₃⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, π_prod, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    constructor
    · rintro ⟨⟨y₁, y₃⟩, h⟩
      have h' : (r₁.A y₁ + (-C) y₃, r₃.A y₃) = (x₁, x₃) := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      have hA1 : r₁.π (r₁.A y₁) = 0 := by
        rw [← LinearMap.mem_ker, ← r₁.exact]
        exact LinearMap.mem_range_self r₁.A y₁
      simp [map_add, map_neg, hA1, hC y₃]
    · intro h
      have hp0 : p (i (r₁.π x₁) + s x₃) = 0 := by rw [h, map_zero]
      have hip : p (i (r₁.π x₁)) = 0 := by
        rw [← LinearMap.mem_ker, ← hex]
        exact LinearMap.mem_range_self i _
      rw [map_add, hip, zero_add, hs] at hp0
      have hx3 : x₃ ∈ LinearMap.ker r₃.π := hp0
      rw [← r₃.exact] at hx3
      obtain ⟨y₃, rfl⟩ := hx3
      rw [← hC y₃, ← map_add, ← map_add] at h
      have hx1C : r₁.π (x₁ + C y₃) = 0 := by
        rw [map_add]
        exact hi (by simpa using h)
      have hx1C' : x₁ + C y₃ ∈ LinearMap.ker r₁.π := hx1C
      rw [← r₁.exact] at hx1C'
      obtain ⟨y₁, hy₁⟩ := hx1C'
      refine ⟨(y₁, y₃), Prod.ext ?_ rfl⟩
      simp [A_prod, hy₁]
  let A₂ : (Fin (r₁.rank + r₃.rank) → R) →ₗ[R] (Fin (r₁.rank + r₃.rank) → R) :=
    eFin.symm.toLinearMap.comp (A_prod.comp eFin.toLinearMap)
  let π₂ : (Fin (r₁.rank + r₃.rank) → R) →ₗ[R] M₂ := π_prod.comp eFin.toLinearMap
  let res₂ : SquareFreeResolution R M₂ :=
    { rank := r₁.rank + r₃.rank
      A := A₂
      π := π₂
      inj := eFin.symm.injective.comp (hA_inj.comp eFin.injective)
      surj := hπ_surj.comp eFin.surjective
      exact := by
        ext x
        simp only [LinearMap.mem_range, LinearMap.mem_ker, A₂, π₂, LinearMap.comp_apply,
          LinearEquiv.coe_coe]
        constructor
        · rintro ⟨y, rfl⟩
          have hy : A_prod (eFin y) ∈ LinearMap.ker π_prod :=
            hex_prod ▸ LinearMap.mem_range_self A_prod (eFin y)
          simpa [LinearMap.mem_ker] using hy
        · intro hx
          have hx' : eFin x ∈ LinearMap.range A_prod := by
            rw [hex_prod, LinearMap.mem_ker]
            exact hx
          obtain ⟨y, hy⟩ := hx'
          exact ⟨eFin.symm y, by simp [hy]⟩ }
  have hdet_conj : LinearMap.det res₂.A = LinearMap.det A_prod := by
    change LinearMap.det (eFin.symm.toLinearMap.comp (A_prod.comp eFin.toLinearMap)) = _
    exact LinearMap.det_conj A_prod eFin.symm
  have hdet_prod : LinearMap.det A_prod = LinearMap.det r₁.A * LinearMap.det r₃.A :=
    det_blockUpper r₁.A (-C) r₃.A
  rw [valLength_eq_neg_log_det K res₂, valLength_eq_neg_log_det K r₁,
    valLength_eq_neg_log_det K r₃, hdet_conj, hdet_prod]
  have hne₁ : ((LinearMap.det r₁.A : R) : K) ≠ 0 :=
    Subtype.coe_ne_coe.mpr (det_ne_zero_of_isTorsion r₁ h₁)
  have hne₃ : ((LinearMap.det r₃.A : R) : K) ≠ 0 :=
    Subtype.coe_ne_coe.mpr (det_ne_zero_of_isTorsion r₃ h₃)
  have hcoe : (((LinearMap.det r₁.A * LinearMap.det r₃.A : R) : K)) =
      ((LinearMap.det r₁.A : R) : K) * ((LinearMap.det r₃.A : R) : K) := rfl
  rw [hcoe, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hne₁) (norm_ne_zero_iff.mpr hne₃)]
  ring

theorem valLength_prod (K : Type u) [NormedField K] [IsUltrametricDist K]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module (NormedField.valuationSubring K) M₁]
    [Module (NormedField.valuationSubring K) M₂]
    (hfp₁ : Module.FinitePresentation (NormedField.valuationSubring K) M₁)
    (hfp₂ : Module.FinitePresentation (NormedField.valuationSubring K) M₂)
    (h₁ : IsTorsion (NormedField.valuationSubring K) M₁)
    (h₂ : IsTorsion (NormedField.valuationSubring K) M₂) :
    valLength K (M₁ × M₂) (@Module.FinitePresentation.prod _ _ _ _ _ _ _ _ hfp₁ hfp₂)
      (isTorsion_of_exact (LinearMap.inl _ _ _) (LinearMap.snd _ _ _)
        (by ext ⟨a, b⟩; simp [eq_comm]) h₁ h₂) =
      valLength K M₁ hfp₁ h₁ + valLength K M₂ hfp₂ h₂ :=
  valLength_add_of_shortExact K (LinearMap.inl _ _ _) (LinearMap.snd _ _ _)
    LinearMap.inl_injective LinearMap.snd_surjective (by ext ⟨a, b⟩; simp [eq_comm])
    hfp₁ (@Module.FinitePresentation.prod _ _ _ _ _ _ _ _ hfp₁ hfp₂) hfp₂ h₁ _ h₂

lemma isTorsion_free_quotient_smul {K : Type u} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} {r : NormedField.valuationSubring K} (hr0 : r ≠ 0) :
    let R := NormedField.valuationSubring K
    let Ksub := LinearMap.range (r • LinearMap.id : (Fin n → R) →ₗ[R] (Fin n → R))
    IsTorsion R ((Fin n → R) ⧸ Ksub) :=
  ⟨r, hr0, fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    change (LinearMap.range (r • LinearMap.id :
      (Fin n → _) →ₗ[_] (Fin n → _))).mkQ (r • x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, rfl⟩⟩

theorem valLength_free_quotient_smul (K : Type u) [NormedField K] [IsUltrametricDist K]
    {n : ℕ} {r : NormedField.valuationSubring K} (hr0 : r ≠ 0) :
    let R := NormedField.valuationSubring K
    let Ksub := LinearMap.range (r • LinearMap.id : (Fin n → R) →ₗ[R] (Fin n → R))
    let Q := (Fin n → R) ⧸ Ksub
    have hfpQ : Module.FinitePresentation R Q :=
      Module.finitePresentation_of_surjective Ksub.mkQ Ksub.mkQ_surjective
        (by
          dsimp only [Ksub]
          rw [Submodule.ker_mkQ, LinearMap.range_eq_map]
          exact Module.Finite.fg_top.map
            (r • LinearMap.id : (Fin n → R) →ₗ[R] (Fin n → R)))
    valLength K Q hfpQ (isTorsion_free_quotient_smul hr0) =
      (n : ℝ) * (-Real.log ‖(r : K)‖) := by
  dsimp only
  let R := NormedField.valuationSubring K
  let Ksub := LinearMap.range (r • LinearMap.id : (Fin n → R) →ₗ[R] (Fin n → R))
  let Q := (Fin n → R) ⧸ Ksub
  let A : (Fin n → R) →ₗ[R] (Fin n → R) := r • LinearMap.id
  have hAinj : Function.Injective A := fun x y h ↦ by
    funext i
    have h' : r * x i = r * y i := congrFun h i
    exact mul_left_cancel₀ (M₀ := R) hr0 h'
  have hex : LinearMap.range A = LinearMap.ker (Submodule.mkQ Ksub) := by
    rw [Submodule.ker_mkQ]
  let res : SquareFreeResolution R Q :=
    { rank := n, A := A, π := Submodule.mkQ Ksub, inj := hAinj,
      surj := Submodule.mkQ_surjective _, exact := hex }
  rw [valLength_eq_neg_log_det K res]
  have hdet : LinearMap.det A = r ^ n := by
    simp [A, LinearMap.det_smul, LinearMap.det_id]
  rw [hdet]
  have hrK : (r : K) ≠ 0 := Subtype.coe_ne_coe.mpr hr0
  have hcoe : (((r ^ n : R) : K)) = (r : K) ^ n := by simp
  rw [hcoe, norm_pow, Real.log_pow]
  ring

end ValLengthDef

section ValEuler

/-- Alternating valuation-length Euler characteristic of a bounded cochain complex `P` of
`R`-modules with finitely presented `R`-torsion cohomology in `[a, b]`. -/
noncomputable def valEulerChar (K : Type u) [NormedField K] [IsUltrametricDist K]
    (a b : ℤ) (P : CochainComplex (ModuleCat.{u} (NormedField.valuationSubring K)) ℤ)
    (hfp : ∀ i, Module.FinitePresentation (NormedField.valuationSubring K) (P.homology i))
    (htor : ∀ i, IsTorsion (NormedField.valuationSubring K) (P.homology i)) : ℝ :=
  ∑ i ∈ Finset.Icc a b,
    ((i.negOnePow : ℤ) : ℝ) * valLength K (P.homology i) (hfp i) (htor i)

theorem valEulerChar_def (K : Type u) [NormedField K] [IsUltrametricDist K]
    (a b : ℤ) (P : CochainComplex (ModuleCat.{u} (NormedField.valuationSubring K)) ℤ)
    (hfp : ∀ i, Module.FinitePresentation (NormedField.valuationSubring K) (P.homology i))
    (htor : ∀ i, IsTorsion (NormedField.valuationSubring K) (P.homology i)) :
    valEulerChar K a b P hfp htor =
      ∑ i ∈ Finset.Icc a b,
        ((i.negOnePow : ℤ) : ℝ) * valLength K (P.homology i) (hfp i) (htor i) := by rfl

@[simp]
theorem valEulerChar_of_lt (K : Type u) [NormedField K] [IsUltrametricDist K]
    {a b : ℤ} (hab : b < a)
    (P : CochainComplex (ModuleCat.{u} (NormedField.valuationSubring K)) ℤ)
    (hfp : ∀ i, Module.FinitePresentation (NormedField.valuationSubring K) (P.homology i))
    (htor : ∀ i, IsTorsion (NormedField.valuationSubring K) (P.homology i)) :
    valEulerChar K a b P hfp htor = 0 := by
  simp [valEulerChar, Finset.Icc_eq_empty_of_lt hab]

theorem valEulerChar_eq_of_quasiIso (K : Type u) [NormedField K] [IsUltrametricDist K]
    (a b : ℤ) {P Q : CochainComplex (ModuleCat.{u} (NormedField.valuationSubring K)) ℤ}
    (φ : P ⟶ Q) [QuasiIso φ]
    (hfpP : ∀ i, Module.FinitePresentation (NormedField.valuationSubring K) (P.homology i))
    (hfpQ : ∀ i, Module.FinitePresentation (NormedField.valuationSubring K) (Q.homology i))
    (htP : ∀ i, IsTorsion (NormedField.valuationSubring K) (P.homology i))
    (htQ : ∀ i, IsTorsion (NormedField.valuationSubring K) (Q.homology i)) :
    valEulerChar K a b P hfpP htP = valEulerChar K a b Q hfpQ htQ := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [valLength_eq_of_linearEquiv K
    (asIso (HomologicalComplex.homologyMap φ i)).toLinearEquiv
    (hfpP i) (hfpQ i) (htP i) (htQ i)]

/-- On a bounded cochain complex `P` in `[a, b]` whose terms `P.X i` are all finitely presented and
`R`-torsion, `valEulerChar` equals the alternating sum of `valLength K (P.X i)`. -/
theorem valEulerChar_eq_sum_X (K : Type u) [NormedField K] [IsUltrametricDist K]
    (a b : ℤ) (P : CochainComplex (ModuleCat.{u} (NormedField.valuationSubring K)) ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hfpX : ∀ i, Module.FinitePresentation (NormedField.valuationSubring K) (P.X i))
    (htX : ∀ i, IsTorsion (NormedField.valuationSubring K) (P.X i))
    (hfpH : ∀ i, Module.FinitePresentation (NormedField.valuationSubring K) (P.homology i))
    (htH : ∀ i, IsTorsion (NormedField.valuationSubring K) (P.homology i)) :
    valEulerChar K a b P hfpH htH =
      ∑ i ∈ Finset.Icc a b,
        ((i.negOnePow : ℤ) : ℝ) * valLength K (P.X i) (hfpX i) (htX i) := by
  let R := NormedField.valuationSubring K
  have _ : TauCeti.IsCoherentRing R := AlgebraicGeometry.isCoherentRing_of_valuationRing R
  let Z (i : ℤ) : Submodule R (P.X i) := LinearMap.ker (P.d i (i + 1)).hom
  let B (i : ℤ) : Submodule R (P.X i) := LinearMap.range (P.d (i - 1) i).hom
  have hcohX (i : ℤ) : Module.IsCoherent R (P.X i) :=
    TauCeti.IsCoherentRing.isCoherent_iff_finitePresentation.mpr (hfpX i)
  have hcohZ (i : ℤ) : Module.IsCoherent R (Z i) := Module.IsCoherent.ker (P.d i (i + 1)).hom
  have hcohB (i : ℤ) : Module.IsCoherent R (B i) := Module.IsCoherent.range (P.d (i - 1) i).hom
  have hfpZ (i : ℤ) : Module.FinitePresentation R (Z i) := (hcohZ i).toFinitePresentation
  have hfpB (i : ℤ) : Module.FinitePresentation R (B i) := (hcohB i).toFinitePresentation
  have htZ (i : ℤ) : IsTorsion R (Z i) :=
    isTorsion_of_injective (Z i).subtype (Z i).injective_subtype (htX i)
  have htB (i : ℤ) : IsTorsion R (B i) :=
    isTorsion_of_injective (B i).subtype (B i).injective_subtype (htX i)
  have hnext (i : ℤ) : (ComplexShape.up ℤ).next i = i + 1 :=
    (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk i (i + 1) rfl)
  have hprev (i : ℤ) : (ComplexShape.up ℤ).prev i = i - 1 :=
    (ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (i - 1) i (by omega))
  have hX_split (i : ℤ) :
      valLength K (P.X i) (hfpX i) (htX i) =
        valLength K (Z i) (hfpZ i) (htZ i) +
          valLength K (B (i + 1)) (hfpB (i + 1)) (htB (i + 1)) := by
    have hi1 : i + 1 - 1 = i := add_sub_cancel_right i 1
    have hB_eq : B (i + 1) = LinearMap.range (P.d i (i + 1)).hom := by
      change LinearMap.range (P.d (i + 1 - 1) (i + 1)).hom = _
      have : ∀ k, k = i →
          LinearMap.range (P.d k (i + 1)).hom = LinearMap.range (P.d i (i + 1)).hom :=
        fun k hk ↦ hk ▸ rfl
      exact this (i + 1 - 1) hi1
    let eB : B (i + 1) ≃ₗ[R] LinearMap.range (P.d i (i + 1)).hom := LinearEquiv.ofEq _ _ hB_eq
    let p : P.X i →ₗ[R] B (i + 1) :=
      eB.symm.toLinearMap.comp (P.d i (i + 1)).hom.rangeRestrict
    have hp : Function.Surjective p :=
      eB.symm.surjective.comp (P.d i (i + 1)).hom.surjective_rangeRestrict
    have hex : LinearMap.range (Z i).subtype = LinearMap.ker p := by
      ext x
      simp [Z, p]
    exact valLength_add_of_shortExact K (Z i).subtype p (Z i).injective_subtype hp hex
      (hfpZ i) (hfpX i) (hfpB (i + 1)) (htZ i) (htX i) (htB (i + 1))
  have hH_split (i : ℤ) :
      valLength K (Z i) (hfpZ i) (htZ i) =
        valLength K (B i) (hfpB i) (htB i) +
          valLength K (P.homology i) (hfpH i) (htH i) := by
    let S := P.sc i
    have hZ_eq : Z i = LinearMap.ker S.g.hom := by
      change LinearMap.ker (P.d i (i + 1)).hom =
        LinearMap.ker (P.d i ((ComplexShape.up ℤ).next i)).hom
      rw [hnext i]
    let eZ : Z i ≃ₗ[R] LinearMap.ker S.g.hom := LinearEquiv.ofEq _ _ hZ_eq
    have hBi_le : B i ≤ Z i := by
      rintro y ⟨x, rfl⟩
      have h0 : (P.d (i - 1) i ≫ P.d i (i + 1)) x = 0 := by rw [P.d_comp_d]; simp
      exact h0
    let ιB : B i →ₗ[R] Z i := Submodule.inclusion hBi_le
    let eH : P.homology i ≃ₗ[R] S.moduleCatLeftHomologyData.H :=
      S.moduleCatHomologyIso.toLinearEquiv
    let qH : Z i →ₗ[R] P.homology i :=
      eH.symm.toLinearMap.comp
        ((Submodule.mkQ (LinearMap.range S.moduleCatToCycles)).comp eZ.toLinearMap)
    have hqH : Function.Surjective qH :=
      eH.symm.surjective.comp ((Submodule.mkQ_surjective _).comp eZ.surjective)
    let ePrev : P.X ((ComplexShape.up ℤ).prev i) ≃ₗ[R] P.X (i - 1) :=
      (eqToIso (congrArg (fun j ↦ P.X j) (hprev i))).toLinearEquiv
    have hd : ∀ {j k : ℤ} (hj : j = k),
        P.d j i = eqToHom (congrArg (fun m ↦ P.X m) hj) ≫ P.d k i := by
      rintro j _ rfl; simp
    have hsf : ∀ x : P.X ((ComplexShape.up ℤ).prev i),
        S.f.hom x = (P.d (i - 1) i).hom (ePrev x) := fun x ↦ by
      change (P.d ((ComplexShape.up ℤ).prev i) i).hom x = _
      rw [hd (hprev i)]
      rfl
    have hex : LinearMap.range ιB = LinearMap.ker qH := by
      ext ⟨y, hy⟩
      have hL : (⟨y, hy⟩ : Z i) ∈ LinearMap.range ιB ↔
          ∃ x : P.X (i - 1), (P.d (i - 1) i).hom x = y := by
        simp only [LinearMap.mem_range, ιB, Submodule.inclusion_apply, Subtype.ext_iff]
        constructor
        · rintro ⟨⟨_, x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨⟨_, x, rfl⟩, rfl⟩
      have hR : (⟨y, hy⟩ : Z i) ∈ LinearMap.ker qH ↔
          ∃ x : P.X ((ComplexShape.up ℤ).prev i), S.f.hom x = y := by
        rw [LinearMap.mem_ker]
        refine (map_eq_zero_iff eH.symm eH.symm.injective).trans ?_
        refine Iff.trans (b := ∃ x : S.X₁, S.moduleCatToCycles x = eZ ⟨y, hy⟩) ?_
          ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩,
           fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
        change S.moduleCatToCycles.range.mkQ (eZ ⟨y, hy⟩) = 0 ↔
          ∃ x, S.moduleCatToCycles x = eZ ⟨y, hy⟩
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
      rw [hL, hR]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨ePrev.symm x, (hsf (ePrev.symm x)).trans (by rw [ePrev.apply_symm_apply, hx])⟩
      · rintro ⟨x, hx⟩
        exact ⟨ePrev x, (hsf x).symm.trans hx⟩
    exact valLength_add_of_shortExact K ιB qH (Submodule.inclusion_injective hBi_le) hqH hex
      (hfpB i) (hfpZ i) (hfpH i) (htB i) (htZ i) (htH i)
  have hH_eq (i : ℤ) :
      valLength K (P.homology i) (hfpH i) (htH i) =
        valLength K (P.X i) (hfpX i) (htX i) -
          valLength K (B (i + 1)) (hfpB (i + 1)) (htB (i + 1)) -
          valLength K (B i) (hfpB i) (htB i) := by
    linarith [hX_split i, hH_split i]
  by_cases hab : a ≤ b
  · rw [valEulerChar]
    have hterm (i : ℤ) :
        ((i.negOnePow : ℤ) : ℝ) * valLength K (P.homology i) (hfpH i) (htH i) =
          ((i.negOnePow : ℤ) : ℝ) * valLength K (P.X i) (hfpX i) (htX i) +
            (((i + 1).negOnePow : ℤ) : ℝ) *
              valLength K (B (i + 1)) (hfpB (i + 1)) (htB (i + 1)) -
            (((i.negOnePow : ℤ) : ℝ) * valLength K (B i) (hfpB i) (htB i)) := by
      have hsign : ((i + 1).negOnePow : ℤ) = - (i.negOnePow : ℤ) := by
        rw [Int.negOnePow_succ]; rfl
      rw [hH_eq i, hsign]
      push_cast
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hBa : valLength K (B a) (hfpB a) (htB a) = 0 := by
      have hz : IsZero (P.X (a - 1)) := P.isZero_of_isStrictlyGE a (a - 1) (by omega)
      have _ := ModuleCat.subsingleton_of_isZero hz
      have hsub : Subsingleton (B a) := ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
        obtain ⟨x, rfl⟩ := hu
        obtain ⟨y, rfl⟩ := hv
        rw [Subsingleton.elim x y]⟩
      rw [valLength_eq_of_linearEquiv K (LinearEquiv.refl R (B a)) (hfpB a)
        (Module.FinitePresentation.of_subsingleton (B a)) (htB a) isTorsion_subsingleton,
        valLength_subsingleton]
    have hBb : valLength K (B (b + 1)) (hfpB (b + 1)) (htB (b + 1)) = 0 := by
      have hz : IsZero (P.X (b + 1)) := P.isZero_of_isStrictlyLE b (b + 1) (by omega)
      have _ := ModuleCat.subsingleton_of_isZero hz
      have hsub : Subsingleton (B (b + 1)) := ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext
        (Subsingleton.elim u v)⟩
      rw [valLength_eq_of_linearEquiv K (LinearEquiv.refl R (B (b + 1))) (hfpB (b + 1))
        (Module.FinitePresentation.of_subsingleton (B (b + 1))) (htB (b + 1))
        isTorsion_subsingleton, valLength_subsingleton]
    have htel :
        (∑ i ∈ Finset.Icc a b,
          (((i + 1).negOnePow : ℤ) : ℝ) *
            valLength K (B (i + 1)) (hfpB (i + 1)) (htB (i + 1))) -
        (∑ i ∈ Finset.Icc a b,
          ((i.negOnePow : ℤ) : ℝ) * valLength K (B i) (hfpB i) (htB i)) = 0 := by
      let f : ℤ → ℝ :=
        fun i ↦ ((i.negOnePow : ℤ) : ℝ) * valLength K (B i) (hfpB i) (htB i)
      have hsum : ∀ n : ℕ, (∑ k ∈ Finset.range n, f (a + k + 1)) -
          (∑ k ∈ Finset.range n, f (a + k)) = f (a + n) - f a := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have h1 : a + ↑(n + 1) = a + ↑n + 1 := by omega
          rw [h1]
          linarith
      let emb : ℕ ↪ ℤ :=
        ⟨fun k : ℕ ↦ a + (k : ℤ), fun x y h ↦ by simp at h; omega⟩
      have hemb (k : ℕ) : emb k = a + (k : ℤ) := rfl
      have hIcc : Finset.Icc a b = (Finset.range ((b - a).toNat + 1)).map emb := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, hemb]
        constructor
        · rintro ⟨ha, hb⟩
          have hnonneg : 0 ≤ i - a := by omega
          refine ⟨(i - a).toNat, ?_, ?_⟩
          · omega
          · rw [Int.toNat_of_nonneg hnonneg]
            omega
        · rintro ⟨k, hk, hki⟩
          omega
      change (∑ i ∈ Finset.Icc a b, f (i + 1)) - (∑ i ∈ Finset.Icc a b, f i) = 0
      rw [hIcc, Finset.sum_map, Finset.sum_map]
      simp_rw [hemb]
      rw [hsum]
      have hfa : f a = 0 := by simp [f, hBa]
      have hfb : f (a + ↑((b - a).toNat + 1)) = 0 := by
        have heq : a + ↑((b - a).toNat + 1) = b + 1 := by omega
        rw [heq]
        simp [f, hBb]
      rw [hfa, hfb, sub_zero]
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    simp [valEulerChar, hemp]

/-- Additivity of `valEulerChar` in short exact sequences of bounded cochain complexes. -/
theorem valEulerChar_add_of_shortExact (K : Type u) [NormedField K] [IsUltrametricDist K]
    (a b : ℤ)
    (S : ShortComplex (CochainComplex (ModuleCat.{u} (NormedField.valuationSubring K)) ℤ))
    (hS : S.ShortExact)
    (_hge₁ : S.X₁.IsStrictlyGE a) (hle₁ : S.X₁.IsStrictlyLE b)
    (_hge₂ : S.X₂.IsStrictlyGE a) (_hle₂ : S.X₂.IsStrictlyLE b)
    (hge₃ : S.X₃.IsStrictlyGE a) (_hle₃ : S.X₃.IsStrictlyLE b)
    (hfp₁ : ∀ i, Module.FinitePresentation (NormedField.valuationSubring K) (S.X₁.homology i))
    (hfp₂ : ∀ i, Module.FinitePresentation (NormedField.valuationSubring K) (S.X₂.homology i))
    (hfp₃ : ∀ i, Module.FinitePresentation (NormedField.valuationSubring K) (S.X₃.homology i))
    (ht₁ : ∀ i, IsTorsion (NormedField.valuationSubring K) (S.X₁.homology i))
    (ht₂ : ∀ i, IsTorsion (NormedField.valuationSubring K) (S.X₂.homology i))
    (ht₃ : ∀ i, IsTorsion (NormedField.valuationSubring K) (S.X₃.homology i)) :
    valEulerChar K a b S.X₂ hfp₂ ht₂ =
      valEulerChar K a b S.X₁ hfp₁ ht₁ + valEulerChar K a b S.X₃ hfp₃ ht₃ := by
  by_cases hab : a ≤ b
  · let R := NormedField.valuationSubring K
    have _ : TauCeti.IsCoherentRing R := AlgebraicGeometry.isCoherentRing_of_valuationRing R
    have hcoh₁ (i : ℤ) : Module.IsCoherent R (S.X₁.homology i) :=
      TauCeti.IsCoherentRing.isCoherent_iff_finitePresentation.mpr (hfp₁ i)
    have hcoh₂ (i : ℤ) : Module.IsCoherent R (S.X₂.homology i) :=
      TauCeti.IsCoherentRing.isCoherent_iff_finitePresentation.mpr (hfp₂ i)
    have hcoh₃ (i : ℤ) : Module.IsCoherent R (S.X₃.homology i) :=
      TauCeti.IsCoherentRing.isCoherent_iff_finitePresentation.mpr (hfp₃ i)
    let fH (i : ℤ) := (HomologicalComplex.homologyMap S.f i).hom
    let gH (i : ℤ) := (HomologicalComplex.homologyMap S.g i).hom
    let δH (i : ℤ) := (hS.δ i (i + 1) rfl).hom
    let δH' (i : ℤ) :=
      (hS.δ (i - 1) i (show (ComplexShape.up ℤ).Rel (i - 1) i from
        ComplexShape.up_mk (i - 1) i (by omega))).hom
    let I₁₂ (i : ℤ) : Submodule R (S.X₂.homology i) := LinearMap.range (fH i)
    let K₃ (i : ℤ) : Submodule R (S.X₃.homology i) := LinearMap.range (gH i)
    let I₃₁ (i : ℤ) : Submodule R (S.X₁.homology (i + 1)) := LinearMap.range (δH i)
    let J₃₁ (i : ℤ) : Submodule R (S.X₁.homology i) := LinearMap.range (δH' i)
    have hfpI₁₂ (i : ℤ) : Module.FinitePresentation R (I₁₂ i) :=
      (Module.IsCoherent.range (fH i)).toFinitePresentation
    have hfpK₃ (i : ℤ) : Module.FinitePresentation R (K₃ i) :=
      (Module.IsCoherent.range (gH i)).toFinitePresentation
    have hfpI₃₁ (i : ℤ) : Module.FinitePresentation R (I₃₁ i) :=
      (Module.IsCoherent.range (δH i)).toFinitePresentation
    have hfpJ₃₁ (i : ℤ) : Module.FinitePresentation R (J₃₁ i) :=
      (Module.IsCoherent.range (δH' i)).toFinitePresentation
    have htI₁₂ (i : ℤ) : IsTorsion R (I₁₂ i) :=
      isTorsion_of_injective (I₁₂ i).subtype (I₁₂ i).injective_subtype (ht₂ i)
    have htK₃ (i : ℤ) : IsTorsion R (K₃ i) :=
      isTorsion_of_injective (K₃ i).subtype (K₃ i).injective_subtype (ht₃ i)
    have htI₃₁ (i : ℤ) : IsTorsion R (I₃₁ i) :=
      isTorsion_of_injective (I₃₁ i).subtype (I₃₁ i).injective_subtype (ht₁ (i + 1))
    have htJ₃₁ (i : ℤ) : IsTorsion R (J₃₁ i) :=
      isTorsion_of_injective (J₃₁ i).subtype (J₃₁ i).injective_subtype (ht₁ i)
    have hex₁ (i : ℤ) : LinearMap.range (δH' i) = LinearMap.ker (fH i) :=
      (hS.homology_exact₁ (i - 1) i (show (ComplexShape.up ℤ).Rel (i - 1) i from
        ComplexShape.up_mk (i - 1) i (by omega))).moduleCat_range_eq_ker
    have hex₂ (i : ℤ) : LinearMap.range (fH i) = LinearMap.ker (gH i) :=
      (hS.homology_exact₂ i).moduleCat_range_eq_ker
    have hex₃ (i : ℤ) : LinearMap.range (gH i) = LinearMap.ker (δH i) :=
      (hS.homology_exact₃ i (i + 1) rfl).moduleCat_range_eq_ker
    have hJ_eq_I (i : ℤ) :
        valLength K (J₃₁ i) (hfpJ₃₁ i) (htJ₃₁ i) =
          valLength K (I₃₁ (i - 1)) (hfpI₃₁ (i - 1)) (htI₃₁ (i - 1)) := by
      have hi1 : i - 1 + 1 = i := by omega
      let isoHom : S.X₁.homology (i - 1 + 1) ≅ S.X₁.homology i :=
        eqToIso (congrArg (fun j ↦ S.X₁.homology j) hi1)
      let eHom : S.X₁.homology (i - 1 + 1) ≃ₗ[R] S.X₁.homology i := isoHom.toLinearEquiv
      have hδ : ∀ {j k : ℤ} (hjk : j + 1 = k) (x : S.X₃.homology j),
          (eqToIso (congrArg (fun m ↦ S.X₁.homology m) hjk)).toLinearEquiv
            ((hS.δ j (j + 1) rfl).hom x) =
            (hS.δ j k (ComplexShape.up_mk j k hjk)).hom x := by
        rintro j _ rfl x; rfl
      have hmap : Submodule.map eHom.toLinearMap (I₃₁ (i - 1)) = J₃₁ i := by
        ext z
        simp only [Submodule.mem_map, I₃₁, J₃₁, LinearMap.mem_range, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, (hδ hi1 x).symm⟩
        · rintro ⟨x, rfl⟩
          exact ⟨δH (i - 1) x, ⟨x, rfl⟩, hδ hi1 x⟩
      let e1 : I₃₁ (i - 1) ≃ₗ[R] Submodule.map eHom.toLinearMap (I₃₁ (i - 1)) :=
        Submodule.equivMapOfInjective eHom.toLinearMap eHom.injective (I₃₁ (i - 1))
      let eSub : I₃₁ (i - 1) ≃ₗ[R] J₃₁ i := e1.trans (LinearEquiv.ofEq _ _ hmap)
      exact (valLength_eq_of_linearEquiv K eSub (hfpI₃₁ (i - 1)) (hfpJ₃₁ i)
        (htI₃₁ (i - 1)) (htJ₃₁ i)).symm
    have hsplit₁ (i : ℤ) :
        valLength K (S.X₁.homology i) (hfp₁ i) (ht₁ i) =
          valLength K (I₃₁ (i - 1)) (hfpI₃₁ (i - 1)) (htI₃₁ (i - 1)) +
            valLength K (I₁₂ i) (hfpI₁₂ i) (htI₁₂ i) := by
      let p : S.X₁.homology i →ₗ[R] I₁₂ i := (fH i).rangeRestrict
      have hp : Function.Surjective p := (fH i).surjective_rangeRestrict
      have hex_i : LinearMap.range (J₃₁ i).subtype = LinearMap.ker p := by
        ext x
        simp [J₃₁, p, LinearMap.mem_ker, hex₁ i]
      rw [← hJ_eq_I i]
      exact valLength_add_of_shortExact K (J₃₁ i).subtype p
        (J₃₁ i).injective_subtype hp hex_i
        (hfpJ₃₁ i) (hfp₁ i) (hfpI₁₂ i) (htJ₃₁ i) (ht₁ i) (htI₁₂ i)
    have hsplit₂ (i : ℤ) :
        valLength K (S.X₂.homology i) (hfp₂ i) (ht₂ i) =
          valLength K (I₁₂ i) (hfpI₁₂ i) (htI₁₂ i) +
            valLength K (K₃ i) (hfpK₃ i) (htK₃ i) := by
      let p : S.X₂.homology i →ₗ[R] K₃ i := (gH i).rangeRestrict
      have hp : Function.Surjective p := (gH i).surjective_rangeRestrict
      have hex_i : LinearMap.range (I₁₂ i).subtype = LinearMap.ker p := by
        ext x
        simp [I₁₂, p, LinearMap.mem_ker, hex₂ i]
      exact valLength_add_of_shortExact K (I₁₂ i).subtype p
        (I₁₂ i).injective_subtype hp hex_i
        (hfpI₁₂ i) (hfp₂ i) (hfpK₃ i) (htI₁₂ i) (ht₂ i) (htK₃ i)
    have hsplit₃ (i : ℤ) :
        valLength K (S.X₃.homology i) (hfp₃ i) (ht₃ i) =
          valLength K (K₃ i) (hfpK₃ i) (htK₃ i) +
            valLength K (I₃₁ i) (hfpI₃₁ i) (htI₃₁ i) := by
      let p : S.X₃.homology i →ₗ[R] I₃₁ i := (δH i).rangeRestrict
      have hp : Function.Surjective p := (δH i).surjective_rangeRestrict
      have hex_i : LinearMap.range (K₃ i).subtype = LinearMap.ker p := by
        ext x
        simp [K₃, p, LinearMap.mem_ker, hex₃ i]
      exact valLength_add_of_shortExact K (K₃ i).subtype p (K₃ i).injective_subtype hp hex_i
        (hfpK₃ i) (hfp₃ i) (hfpI₃₁ i) (htK₃ i) (ht₃ i) (htI₃₁ i)
    have hIa : valLength K (I₃₁ (a - 1)) (hfpI₃₁ (a - 1)) (htI₃₁ (a - 1)) = 0 := by
      have _ := hge₃
      have hz : IsZero (S.X₃.X (a - 1)) :=
        CochainComplex.isZero_of_isStrictlyGE S.X₃ a (a - 1) (by omega)
      have _ : Subsingleton (S.X₃.homology (a - 1)) := ModuleCat.subsingleton_of_isZero
        (ShortComplex.isZero_homology_of_isZero_X₂ (S.X₃.sc (a - 1)) hz)
      have _ : Subsingleton (I₃₁ (a - 1)) := ⟨fun ⟨_, x, hx⟩ ⟨_, y, hy⟩ ↦ by
        have hxy : x = y := Subsingleton.elim x y
        subst hxy
        exact Subtype.ext (hx.symm.trans hy)⟩
      rw [valLength_eq_of_linearEquiv K (LinearEquiv.refl R _) (hfpI₃₁ (a - 1))
        (Module.FinitePresentation.of_subsingleton (I₃₁ (a - 1))) (htI₃₁ (a - 1))
        isTorsion_subsingleton, valLength_subsingleton]
    have hIb : valLength K (I₃₁ b) (hfpI₃₁ b) (htI₃₁ b) = 0 := by
      have _ := hle₁
      have hz : IsZero (S.X₁.X (b + 1)) :=
        CochainComplex.isZero_of_isStrictlyLE S.X₁ b (b + 1) (by omega)
      have _ : Subsingleton (S.X₁.homology (b + 1)) := ModuleCat.subsingleton_of_isZero
        (ShortComplex.isZero_homology_of_isZero_X₂ (S.X₁.sc (b + 1)) hz)
      have _ : Subsingleton (I₃₁ b) := ⟨fun ⟨x, _⟩ ⟨y, _⟩ ↦ Subtype.ext
        (Subsingleton.elim x y)⟩
      rw [valLength_eq_of_linearEquiv K (LinearEquiv.refl R _) (hfpI₃₁ b)
        (Module.FinitePresentation.of_subsingleton (I₃₁ b)) (htI₃₁ b)
        isTorsion_subsingleton, valLength_subsingleton]
    let g : ℤ → ℝ :=
      fun i ↦ ((i.negOnePow : ℤ) : ℝ) * valLength K (I₃₁ i) (hfpI₃₁ i) (htI₃₁ i)
    have hterm (i : ℤ) :
        ((i.negOnePow : ℤ) : ℝ) * valLength K (S.X₂.homology i) (hfp₂ i) (ht₂ i) -
          ((i.negOnePow : ℤ) : ℝ) * valLength K (S.X₁.homology i) (hfp₁ i) (ht₁ i) -
          ((i.negOnePow : ℤ) : ℝ) * valLength K (S.X₃.homology i) (hfp₃ i) (ht₃ i) =
          g (i - 1) - g i := by
      have hsign : ((i - 1).negOnePow : ℤ) = - (i.negOnePow : ℤ) := by
        have h := Int.negOnePow_succ (i - 1)
        rw [show i - 1 + 1 = i by omega] at h
        rw [neg_eq_iff_eq_neg.mp h.symm, Units.val_neg]
      have h1 := hsplit₁ i
      have h2 := hsplit₂ i
      have h3 := hsplit₃ i
      dsimp only [g]
      rw [hsign]
      push_cast
      rw [h1, h2, h3]
      ring
    have hdiff : valEulerChar K a b S.X₂ hfp₂ ht₂ -
        valEulerChar K a b S.X₁ hfp₁ ht₁ - valEulerChar K a b S.X₃ hfp₃ ht₃ = 0 := by
      rw [valEulerChar, valEulerChar, valEulerChar, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      simp_rw [hterm]
      let emb : ℕ ↪ ℤ :=
        ⟨fun k : ℕ ↦ a + (k : ℤ), fun x y h ↦ by simp at h; omega⟩
      have hemb (k : ℕ) : emb k = a + (k : ℤ) := rfl
      have hIcc : Finset.Icc a b = (Finset.range ((b - a).toNat + 1)).map emb := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, hemb]
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨(i - a).toNat, by omega, ?_⟩
          rw [Int.toNat_of_nonneg (by omega)]
          omega
        · rintro ⟨k, hk, hki⟩
          omega
      rw [hIcc, Finset.sum_map]
      simp_rw [hemb]
      have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (g (a + ↑k - 1) - g (a + ↑k)) =
          g (a - 1) - g (a + ↑n - 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h1 : a + ↑(n + 1) - 1 = a + ↑n := by omega
          rw [Finset.sum_range_succ, ih, h1]
          ring
      rw [htel]
      have hga : g (a - 1) = 0 := by simp [g, hIa]
      have hgb : g (a + ↑((b - a).toNat + 1) - 1) = 0 := by
        rw [show a + ↑((b - a).toNat + 1) - 1 = b by omega]
        simp [g, hIb]
      rw [hga, hgb, sub_zero]
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    simp [valEulerChar, hemp]

/-- The quotient complex `P / r P` for a cochain complex `P` of `R`-modules and `r : R`. -/
@[expose]
noncomputable def quotSmulComplex {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (r : R) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of
    (fun i ↦ ModuleCat.of R
      ((P.X i) ⧸ LinearMap.range (r • LinearMap.id : P.X i →ₗ[R] P.X i)))
    (fun i ↦ ModuleCat.ofHom <| Submodule.liftQ _ ((Submodule.mkQ _).comp (P.d i (i + 1)).hom)
      (by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
          map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨(P.d i (i + 1)).hom x, rfl⟩))
    (fun i ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun q ↦ ?_)
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
      have h0 : (P.d i (i + 1) ≫ P.d (i + 1) (i + 1 + 1)) = 0 :=
        P.d_comp_d i (i + 1) (i + 1 + 1)
      have h0' : (P.d (i + 1) (i + 1 + 1)).hom ((P.d i (i + 1)).hom y) = 0 := by
        change (P.d i (i + 1) ≫ P.d (i + 1) (i + 1 + 1)).hom y = 0
        rw [h0]
        rfl
      change Submodule.mkQ
        (LinearMap.range (r • LinearMap.id : P.X (i + 1 + 1) →ₗ[R] P.X (i + 1 + 1)))
        ((P.d (i + 1) (i + 1 + 1)).hom ((P.d i (i + 1)).hom y)) = 0
      rw [h0', map_zero])

@[simp]
lemma quotSmulComplex_X {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (r : R) (i : ℤ) :
    (quotSmulComplex P r).X i =
      ModuleCat.of R
        ((P.X i) ⧸ LinearMap.range (r • LinearMap.id : P.X i →ₗ[R] P.X i)) := rfl

lemma quotSmulComplex_d_mkQ {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (r : R) (i : ℤ) (x : P.X i) :
    ((quotSmulComplex P r).d i (i + 1)).hom
        (Submodule.mkQ (LinearMap.range (r • LinearMap.id : P.X i →ₗ[R] P.X i)) x) =
      Submodule.mkQ (LinearMap.range (r • LinearMap.id : P.X (i + 1) →ₗ[R] P.X (i + 1)))
        ((P.d i (i + 1)).hom x) := by
  dsimp only [quotSmulComplex]
  rw [CochainComplex.of_d]
  rfl

lemma quotSmulComplex_isStrictlyGE {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (r : R) (a : ℤ) [P.IsStrictlyGE a] :
    (quotSmulComplex P r).IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  have hz : IsZero (P.X i) := P.isZero_of_isStrictlyGE a i hi
  have _ := ModuleCat.subsingleton_of_isZero hz
  have hsub : Subsingleton ((quotSmulComplex P r).X i) := by
    rw [quotSmulComplex_X]
    exact ⟨fun x y ↦ by
      obtain ⟨x', rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨y', rfl⟩ := Submodule.mkQ_surjective _ y
      rw [Subsingleton.elim x' y']⟩
  exact ModuleCat.isZero_of_subsingleton _

lemma quotSmulComplex_isStrictlyLE {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (r : R) (b : ℤ) [P.IsStrictlyLE b] :
    (quotSmulComplex P r).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  have hz : IsZero (P.X i) := P.isZero_of_isStrictlyLE b i hi
  have _ := ModuleCat.subsingleton_of_isZero hz
  have hsub : Subsingleton ((quotSmulComplex P r).X i) := by
    rw [quotSmulComplex_X]
    exact ⟨fun x y ↦ by
      obtain ⟨x', rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨y', rfl⟩ := Submodule.mkQ_surjective _ y
      rw [Subsingleton.elim x' y']⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- For a bounded complex `P` of finite free `R`-modules and nonzero `r : R`,
`valEulerChar K a b (P / r P) = (-Real.log ‖(r : K)‖) * χ(P ⊗_R K)`. -/
theorem valEulerChar_quotient_smul (K : Type u) [NormedField K] [IsUltrametricDist K]
    (a b : ℤ) (P : CochainComplex (ModuleCat.{u} (NormedField.valuationSubring K)) ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hfin : ∀ i, Module.Finite (NormedField.valuationSubring K) (P.X i))
    (hfree : ∀ i, Module.Free (NormedField.valuationSubring K) (P.X i))
    {r : NormedField.valuationSubring K} (hr0 : r ≠ 0) :
    let R := NormedField.valuationSubring K
    let Q := quotSmulComplex P r
    have hfpH : ∀ i, Module.FinitePresentation R (Q.homology i) := by
      intro i
      have _ : TauCeti.IsCoherentRing R := AlgebraicGeometry.isCoherentRing_of_valuationRing R
      have _ (j : ℤ) : Module.FinitePresentation R (P.X j) :=
        have _ := hfin j; have _ := hfree j; Module.finitePresentation_of_projective R (P.X j)
      have hcohQ (j : ℤ) : Module.IsCoherent R (Q.X j) := by
        rw [quotSmulComplex_X]
        have _ : Module.IsCoherent R (P.X j) :=
          TauCeti.IsCoherentRing.isCoherent_iff_finitePresentation.mpr inferInstance
        exact Module.IsCoherent.coker (r • LinearMap.id : P.X j →ₗ[R] P.X j)
      have _ : Module.IsCoherent R ((Q.sc i).X₁) := hcohQ ((ComplexShape.up ℤ).prev i)
      have _ : Module.IsCoherent R ((Q.sc i).X₂) := hcohQ i
      have _ : Module.IsCoherent R ((Q.sc i).X₃) := hcohQ ((ComplexShape.up ℤ).next i)
      have _ : Module.Finite R ((Q.sc i).X₁) := inferInstance
      have _ : Module.IsCoherent R (LinearMap.ker (Q.sc i).g.hom) :=
        Module.IsCoherent.ker _
      have hsc : Module.IsCoherent R ((Q.sc i).moduleCatLeftHomologyData.H) :=
        Module.IsCoherent.coker (Q.sc i).moduleCatToCycles
      exact (Module.IsCoherent.of_equiv
        (Q.sc i).moduleCatHomologyIso.toLinearEquiv.symm).toFinitePresentation
    have htH : ∀ i, IsTorsion R (Q.homology i) := fun i ↦ by
      refine ⟨r, hr0, fun z ↦ ?_⟩
      have hsurj : Function.Surjective (Q.sc i).homologyπ.hom :=
        (ModuleCat.epi_iff_surjective (Q.sc i).homologyπ).mp inferInstance
      obtain ⟨c, rfl⟩ := hsurj z
      have hc0 : r • c = 0 := by
        apply (ModuleCat.mono_iff_injective (Q.sc i).iCycles).mp inferInstance
        rw [map_smul, map_zero]
        have hx : ∀ x : Q.X i, r • x = 0 := fun x ↦ by
          let eQ : Q.X i ≃ₗ[R] ((P.X i) ⧸
              LinearMap.range (r • LinearMap.id : P.X i →ₗ[R] P.X i)) :=
            (eqToIso (quotSmulComplex_X P r i)).toLinearEquiv
          obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (eQ x)
          apply eQ.injective
          rw [map_smul, map_zero, ← hy]
          change (r • LinearMap.id : P.X i →ₗ[R] P.X i).range.mkQ (r • y) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨y, rfl⟩
        exact hx _
      exact (map_smul (Q.sc i).homologyπ.hom r c).symm.trans (by rw [hc0, map_zero])
    valEulerChar K a b Q hfpH htH =
      (-Real.log ‖(r : K)‖) *
        ((((ModuleCat.extendScalars R.subtype).mapHomologicalComplex (.up ℤ)).obj
          P).homologyEulerChar : ℝ) := by
  dsimp only
  let R := NormedField.valuationSubring K
  let Q := quotSmulComplex P r
  have _ : TauCeti.IsCoherentRing R := AlgebraicGeometry.isCoherentRing_of_valuationRing R
  have _ : Q.IsStrictlyGE a := quotSmulComplex_isStrictlyGE P r a
  have _ : Q.IsStrictlyLE b := quotSmulComplex_isStrictlyLE P r b
  have hfpX : ∀ i, Module.FinitePresentation R (Q.X i) := fun i ↦ by
    have _ := hfin i; have _ := hfree i
    have _ : Module.FinitePresentation R (P.X i) :=
      Module.finitePresentation_of_projective R (P.X i)
    have _ : Module.IsCoherent R (P.X i) :=
      TauCeti.IsCoherentRing.isCoherent_iff_finitePresentation.mpr inferInstance
    rw [quotSmulComplex_X]
    exact (Module.IsCoherent.coker
      (r • LinearMap.id : P.X i →ₗ[R] P.X i)).toFinitePresentation
  have htX : ∀ i, IsTorsion R (Q.X i) := fun i ↦
    ⟨r, hr0, fun x ↦ by
      let eQ : Q.X i ≃ₗ[R] ((P.X i) ⧸
          LinearMap.range (r • LinearMap.id : P.X i →ₗ[R] P.X i)) :=
        (eqToIso (quotSmulComplex_X P r i)).toLinearEquiv
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (eQ x)
      apply eQ.injective
      rw [map_smul, map_zero, ← hy]
      change (r • LinearMap.id : P.X i →ₗ[R] P.X i).range.mkQ (r • y) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨y, rfl⟩⟩
  rw [valEulerChar_eq_sum_X K a b Q hfpX htX]
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R K)
  let PK := (F.mapHomologicalComplex (.up ℤ)).obj P
  have hPK_fin : ∀ i, Module.Finite K (PK.X i) := fun i ↦ by
    have _ := hfin i
    exact Module.Finite.equiv (ModuleCat.extendScalarsAlgebraMapIso (P.X i)).toLinearEquiv.symm
  have hPK_ge : CochainComplex.IsStrictlyGE PK a := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact F.map_isZero (P.isZero_of_isStrictlyGE a i hi)
  have hPK_le : CochainComplex.IsStrictlyLE PK b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact F.map_isZero (P.isZero_of_isStrictlyLE b i hi)
  have heuler : (PK.homologyEulerChar : ℝ) =
      ∑ i ∈ Finset.Icc a b,
        ((i.negOnePow : ℤ) : ℝ) * (Module.finrank K (PK.X i) : ℝ) := by
    rw [← CochainComplex.eulerChar_eq_homologyEulerChar PK hPK_fin a b,
      HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset PK (Finset.Icc a b)
        (HomologicalComplex.finrankSupport_X_subset_Icc PK a b)]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ComplexShape.χ, ComplexShape.eulerCharSignsUpInt_χ]
  change _ = (-Real.log ‖(r : K)‖) * (PK.homologyEulerChar : ℝ)
  rw [heuler, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have _ := hfin i
  have _ := hfree i
  let n := Module.finrank R (P.X i)
  let b0 := Module.Free.chooseBasis R (P.X i)
  let bR := b0.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b0).symm)
  let eP : (Fin n → R) ≃ₗ[R] P.X i :=
    (Finsupp.linearEquivFunOnFinite R R (Fin n)).symm ≪≫ₗ bR.repr.symm
  have hmap : Submodule.map eP.toLinearMap
      (LinearMap.range (r • LinearMap.id : (Fin n → R) →ₗ[R] (Fin n → R))) =
      LinearMap.range (r • LinearMap.id : P.X i →ₗ[R] P.X i) := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨eP x, by rw [map_smul]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨r • eP.symm x, ⟨eP.symm x, rfl⟩, by rw [map_smul, eP.apply_symm_apply]⟩
  let Q₀ := (Fin n → R) ⧸
    LinearMap.range (r • LinearMap.id : (Fin n → R) →ₗ[R] (Fin n → R))
  let eQ' : Q₀ ≃ₗ[R] Q.X i :=
    (Submodule.Quotient.equiv _ _ eP hmap).trans
      (eqToIso (quotSmulComplex_X P r i).symm).toLinearEquiv
  have hrankK : Module.finrank K (PK.X i) = n := by
    change Module.finrank K (F.obj (P.X i)) = n
    rw [(ModuleCat.extendScalarsAlgebraMapIso (S := K) (P.X i)).toLinearEquiv.finrank_eq,
      Module.finrank_baseChange]
  have _ : Module.IsCoherent R (Q.X i) :=
    TauCeti.IsCoherentRing.isCoherent_iff_finitePresentation.mpr (hfpX i)
  have hfpQ₀ : Module.FinitePresentation R Q₀ :=
    (Module.IsCoherent.of_equiv eQ'.symm).toFinitePresentation
  have htQ₀ : IsTorsion R Q₀ := isTorsion_free_quotient_smul hr0
  rw [hrankK, ← valLength_eq_of_linearEquiv K eQ' hfpQ₀ (hfpX i) htQ₀ (htX i),
    valLength_free_quotient_smul K hr0]
  ring

end ValEuler

end AlgebraicGeometry.ValLength
