module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # Lion-Vergne-Perrin Triple Maslov Index and Eight-Root Weil Factor Identities -/
@[expose] public section
open Module QuadraticMap
open LinearMap (BilinForm)
open QuadraticAlgebra (C re_add re_smul re_neg re_mul im_mul re_star im_star)
open scoped BigOperators Matrix
namespace RepresentationTheory.ClassicalGroups.TripleMaslovSignature
/-- A bilinear form `ω` on an `F`-module `W` is symplectic when alternating and nondegenerate. -/
def IsSymplecticForm {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] (ω : BilinForm F W) :
    Prop := ω.IsAlt ∧ ω.Nondegenerate
/-- A submodule `U` is isotropic with respect to `ω` when `U ≤ ω.orthogonal U`. -/
def IsIsotropic {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] (ω : BilinForm F W) (U :
    Submodule F W) : Prop := U ≤ ω.orthogonal U
/-- A submodule `L` is Lagrangian (maximal isotropic) when `ω.orthogonal L = L`. -/
def IsLagrangian {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] (ω : BilinForm F W) (L :
    Submodule F W) : Prop := ω.orthogonal L = L
/-- Every Lagrangian submodule is isotropic. -/
theorem IsLagrangian.isIsotropic {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] {ω :
    BilinForm F W} {L : Submodule F W} (hL : IsLagrangian ω L) : IsIsotropic ω L := by rw
    [IsIsotropic, hL]
/-- Every Lagrangian in a finite-dimensional symplectic module has half the ambient dimension. -/
theorem IsLagrangian.two_mul_finrank {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {ω : BilinForm F W} (hω : IsSymplecticForm ω) {L : Submodule F W} (hL :
    IsLagrangian ω L) : 2 * finrank F L = finrank F W := by
  have horth := BilinForm.finrank_add_finrank_orthogonal hω.1.isRefl L
  rw [BilinForm.orthogonal_top_eq_bot hω.2, inf_bot_eq, finrank_bot, add_zero, hL] at horth
  omega
/-- Over a finite-dimensional symplectic module, `L` is Lagrangian iff isotropic of half rank. -/
theorem isLagrangian_iff_finrank {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {ω : BilinForm F W} (hω : IsSymplecticForm ω) (L : Submodule F W) :
    IsLagrangian ω L ↔ IsIsotropic ω L ∧ 2 * finrank F L = finrank F W := by
  refine ⟨fun hL => ⟨hL.isIsotropic, hL.two_mul_finrank hω⟩, fun ⟨hiso, hdim⟩ => ?_⟩
  have horth := BilinForm.finrank_add_finrank_orthogonal hω.1.isRefl L
  rw [BilinForm.orthogonal_top_eq_bot hω.2, inf_bot_eq, finrank_bot, add_zero] at horth
  exact (Submodule.eq_of_le_of_finrank_eq hiso (by omega)).symm
private theorem orth_inf {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F
    W] {ω : BilinForm F W} (hω : IsSymplecticForm ω) (A B : Submodule F W) : ω.orthogonal (A ⊓ B) =
    ω.orthogonal A ⊔ ω.orthogonal B := by
  have hsup : ∀ X Y : Submodule F W, ω.orthogonal (X ⊔ Y) = ω.orthogonal X ⊓ ω.orthogonal Y := fun X
    Y => Submodule.ext fun x => ⟨fun h => ⟨fun a ha => h a (Submodule.mem_sup_left ha), fun b hb =>
    h b (Submodule.mem_sup_right hb)⟩, fun ⟨ha, hb⟩ _ hy =>
      (Submodule.mem_sup.mp hy).elim fun a ⟨haA, b, hbB, h⟩ => by simp [← h, ha a haA, hb b hbB]⟩
  have hd := BilinForm.orthogonal_orthogonal hω.2 hω.1.isRefl
  rw [← hd A, ← hd B, ← hsup, hd, hd, hd]
private theorem notMem_fin {F W : Type*} [Field F] [CharZero F] [AddCommGroup W] [Module F W] : ∀ {m
    : ℕ} (S : Fin m → Submodule F W), (∀ j, S j ≠ ⊤) → ∃ x : W, ∀ j, x ∉ S j
  | 0, _, _ => ⟨0, fun j => (Nat.not_lt_zero _ j.2).elim⟩
  | m + 1, S, hS => by
      obtain ⟨u, hu⟩ := notMem_fin (fun j : Fin m => S j.castSucc) (fun j => hS j.castSucc)
      obtain ⟨v, hv⟩ : ∃ v : W, v ∉ S (Fin.last m) := not_forall.mp fun hall => hS (Fin.last m)
        (Submodule.eq_top_iff'.mpr hall)
      by_contra hnone
      push Not at hnone
      choose f hf using fun t : Fin (m + 2) => hnone (u + (t.1 : F) • v)
      obtain ⟨t₁, t₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
      have hdiff := Submodule.sub_mem (S (f t₁)) (hf t₁) (hfeq ▸ hf t₂)
      rw [(add_sub_add_left_eq_sub _ _ u).trans (sub_smul (t₁.1 : F) (t₂.1 : F) v).symm] at hdiff
      have hv_m : v ∈ S (f t₁) := by
        simpa [show (t₁.1 : F) - (t₂.1 : F) ≠ 0 from fun hz => hne (Fin.ext (Nat.cast_injective
          (sub_eq_zero.mp hz)))] using Submodule.smul_mem (S (f t₁)) ((t₁.1 : F) - (t₂.1 : F))⁻¹
          hdiff
      have hu_m : u ∈ S (f t₁) := by
        simpa using Submodule.sub_mem (S (f t₁)) (hf t₁) (Submodule.smul_mem _ (t₁.1 : F) hv_m)
      exact (Fin.lastCases (motive := fun j => u ∈ S j → v ∈ S j → False) (fun _ hvl => hv hvl) (fun
        j₀ huj _ => hu j₀ huj) (f t₁)) hu_m hv_m
/-- Every finite family of Lagrangians over a char-zero field admits a transverse Lagrangian. -/
theorem exists_transverse_lagrangian {F W : Type*} [Field F] [CharZero F] [AddCommGroup W] [Module F
    W] [FiniteDimensional F W] {ω : BilinForm F W} (hω : IsSymplecticForm ω) {k : ℕ} (L : Fin k →
    Submodule F W) (hL : ∀ i, IsLagrangian ω (L i)) : ∃ M : Submodule F W, IsLagrangian ω M ∧ ∀ i,
    Disjoint (L i) M := by
  suffices hstep : ∀ (d : ℕ) (U : Submodule F W), IsIsotropic ω U → (∀ i, Disjoint (L i) U) →
    finrank F W - finrank F U = d → ∃ M, IsLagrangian ω M ∧ ∀ i, Disjoint (L i) M from hstep
    (finrank F W - finrank F (⊥ : Submodule F W)) ⊥ bot_le (fun _ => disjoint_bot_right) rfl
  refine fun d => Nat.strong_induction_on d fun d ih U hU hdisj hd => ?_
  let P := ω.orthogonal U
  if hPU : P ≤ U then exact ⟨U, le_antisymm hPU hU, hdisj⟩ else
    have hU_ne : U.comap P.subtype ≠ ⊤ := fun htop => hPU fun p hp => Submodule.mem_comap.mp (htop ▸
      Submodule.mem_top : (⟨p, hp⟩ : P) ∈ _)
    have hdimP : finrank F P = finrank F W - finrank F U := BilinForm.finrank_orthogonal hω.2 U
    have hU_lt_P : finrank F U < finrank F P := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
      hU hPU)
    have hLi_ne : ∀ i : Fin k, (U ⊔ L i).comap P.subtype ≠ ⊤ := fun i htop => by
      have hP_le : P ≤ U ⊔ L i := fun p hp => Submodule.mem_comap.mp (htop ▸ Submodule.mem_top :
        (⟨p, hp⟩ : P) ∈ _)
      have hMod : P = U ⊔ (L i ⊓ P) := le_antisymm (fun p hp => by
        rcases Submodule.mem_sup.mp (hP_le hp) with ⟨u, hu, l, hl, rfl⟩
        exact Submodule.add_mem_sup hu ⟨hl, by simpa using P.sub_mem hp (hU hu)⟩)
        (sup_le hU inf_le_right)
      have hfr_sup := Submodule.finrank_sup_add_finrank_inf_eq (L i) U
      rw [(hdisj i).eq_bot, finrank_bot, add_zero] at hfr_sup
      have hfr_inf := BilinForm.finrank_orthogonal hω.2 (L i ⊓ P)
      rw [orth_inf hω, hL i, BilinForm.orthogonal_orthogonal hω.2 hω.1.isRefl, hfr_sup] at hfr_inf
      have hfr_P_le := Submodule.finrank_sup_add_finrank_inf_eq U (L i ⊓ P)
      rw [← hMod] at hfr_P_le
      have h2Li := (hL i).two_mul_finrank hω
      omega
    obtain ⟨v, hv⟩ := notMem_fin (Fin.cons (U.comap P.subtype) (fun i => (U ⊔ L i).comap P.subtype))
      (Fin.cases hU_ne hLi_ne)
    let U' := U ⊔ Submodule.span F {v.1}
    have hU'_iso : IsIsotropic ω U' := fun x hx y hy => by
      rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, s₁, hs₁, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, s₂, hs₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hs₁ with ⟨c₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hs₂ with ⟨c₂, rfl⟩
      simp [hU hu₁ u₂ hu₂, v.2 u₂ hu₂, hω.1.isRefl u₁ v.1 (v.2 u₁ hu₁), hω.1.self_eq_zero v.1]
    have hU'_disj : ∀ i, Disjoint (L i) U' := fun i => Submodule.disjoint_def.mpr fun l hl hU' => by
        rcases Submodule.mem_sup.mp hU' with ⟨u, hu, s, hs, hus⟩
        rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
        if hc : c = 0 then
          rw [hc, zero_smul, add_zero] at hus
          exact Submodule.disjoint_def.mp (hdisj i) l hl (hus ▸ hu)
        else
          exact False.elim ((by simpa using hv i.succ : v.1 ∉ U ⊔ L i) ((show v.1 = c⁻¹ • (-u) + c⁻¹
            • l by
              rw [← smul_add, ← hus, neg_add_cancel_left, inv_smul_smul₀ hc]) ▸
              Submodule.add_mem_sup (U.smul_mem c⁻¹ (U.neg_mem hu)) ((L i).smul_mem c⁻¹ hl)))
    have hU_lt_U' : finrank F U < finrank F U' := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      le_sup_left fun heq => (by simpa using hv 0 : v.1 ∉ U) (heq ▸ Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self v.1)))
    have hle_W := Submodule.finrank_le U'
    exact ih (finrank F W - finrank F U') (by omega) U' hU'_iso hU'_disj rfl
section DarbouxPolarization
open Matrix
/-- Standard Darboux alternating bilinear form `ω((x₁, y₁), (x₂, y₂)) = x₁ ⬝ᵥ y₂ - x₂ ⬝ᵥ y₁`. -/
def darbouxForm (N : ℕ) (F : Type*) [CommRing F] : BilinForm F ((Fin N → F) × (Fin N → F)) :=
  let b := (1 : Matrix (Fin N) (Fin N) F).toBilin'
  b.compl₁₂ (LinearMap.fst F _ _) (LinearMap.snd F _ _) - b.compl₁₂ (LinearMap.snd F _ _)
    (LinearMap.fst F _ _)
@[simp] private theorem darbouxForm_apply {N : ℕ} {F : Type*} [CommRing F] (u v : (Fin N → F) × (Fin
    N → F)) : darbouxForm N F u v = u.1 ⬝ᵥ v.2 - v.1 ⬝ᵥ u.2 := by
  simp [darbouxForm, toBilin'_apply', dotProduct_comm u.2 v.1]
/-- Over any field, `darbouxForm N F` is a symplectic form. -/
theorem isSymplecticForm_darbouxForm (N : ℕ) (F : Type*) [Field F] : IsSymplecticForm (darbouxForm N
    F) := by
  have halt : (darbouxForm N F).IsAlt := fun u => by simp [darbouxForm_apply]
  refine ⟨halt, (LinearMap.IsRefl.nondegenerate_iff_separatingLeft halt.isRefl).mpr fun u hu => ?_⟩
  exact Prod.ext (funext fun i => by simpa [darbouxForm_apply] using hu (0, Pi.single i 1)) (funext
    fun i => by simpa [darbouxForm_apply] using hu (Pi.single i 1, 0))
/-- Local existence of a concrete symplectic form on `(Fin 2 → ℚ) × (Fin 2 → ℚ)`. -/
theorem exists_isSymplecticForm : ∃ ω : BilinForm ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)), IsSymplecticForm ω
    := ⟨darbouxForm 2 ℚ, isSymplecticForm_darbouxForm 2 ℚ⟩
/-- The vertical fiber `{0} × (Fin N → F)` in standard Darboux coordinates. -/
def verticalFiber (N : ℕ) (F : Type*) [CommRing F] : Submodule F ((Fin N → F) × (Fin N → F)) :=
    LinearMap.ker (LinearMap.fst F (Fin N → F) (Fin N → F))
/-- The graph submodule `{(x, S *ᵥ x) | x : Fin N → F}` of a matrix `S`. -/
def graphSubmodule {N : ℕ} {F : Type*} [CommRing F] (S : Matrix (Fin N) (Fin N) F) : Submodule F
    ((Fin N → F) × (Fin N → F)) := LinearMap.range ((LinearMap.id : (Fin N → F) →ₗ[F] (Fin N →
    F)).prod S.mulVecLin)
@[simp] private theorem mem_graphSubmodule_iff {N : ℕ} {F : Type*} [CommRing F] {S : Matrix (Fin N)
    (Fin N) F} {u : (Fin N → F) × (Fin N → F)} : u ∈ graphSubmodule S ↔ S *ᵥ u.1 = u.2 := by
  simp only [graphSubmodule, LinearMap.mem_range, LinearMap.prod_apply, LinearMap.id_coe,
    Prod.ext_iff]
  exact ⟨fun ⟨x, hx1, hx2⟩ => hx1 ▸ hx2, fun h => ⟨u.1, rfl, h⟩⟩
/-- The vertical fiber `{0} × F^N` is Lagrangian for `darbouxForm N F`. -/
theorem isLagrangian_verticalFiber (N : ℕ) (F : Type*) [CommRing F] : IsLagrangian (darbouxForm N F)
    (verticalFiber N F) := Submodule.ext fun u => by
  simp only [BilinForm.mem_orthogonal_iff, verticalFiber, LinearMap.mem_ker, LinearMap.fst_apply]
  refine ⟨fun h => funext fun i => ?_, fun hu0 v hv0 => by simp [darbouxForm_apply, hu0, hv0]⟩
  simpa [darbouxForm_apply, dotProduct_single] using h (0, Pi.single i 1) rfl
/-- Local existence of an isotropic submodule in Darboux coordinates. -/
theorem exists_isIsotropic : ∃ U : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)), IsIsotropic (darbouxForm
    2 ℚ) U := ⟨verticalFiber 2 ℚ, (isLagrangian_verticalFiber 2 ℚ).isIsotropic⟩
/-- Local existence of a Lagrangian submodule in Darboux coordinates. -/
theorem exists_isLagrangian : ∃ L : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)), IsLagrangian
    (darbouxForm 2 ℚ) L := ⟨verticalFiber 2 ℚ, isLagrangian_verticalFiber 2 ℚ⟩
/-- `graphSubmodule S` is Lagrangian in `darbouxForm N F` if and only if `S` is symmetric. -/
theorem isLagrangian_graphSubmodule_iff {N : ℕ} {F : Type*} [CommRing F] (S : Matrix (Fin N) (Fin N)
    F) : IsLagrangian (darbouxForm N F) (graphSubmodule S) ↔ S.IsSymm := by
  refine ⟨fun hL => Matrix.ext fun i j => ?_, fun hsymm => Submodule.ext fun u => ?_⟩
  · have hij : (Pi.single j 1, S *ᵥ Pi.single j 1) ∈
        (darbouxForm N F).orthogonal (graphSubmodule S) := by rw [hL, mem_graphSubmodule_iff]
    have hpair := hij (Pi.single i 1, S *ᵥ Pi.single i 1) (by simp)
    simp only [darbouxForm_apply, single_dotProduct, one_mul, mulVec_single_one, sub_eq_zero,
      col_apply] at hpair
    simpa [transpose_apply] using hpair.symm
  · simp only [BilinForm.mem_orthogonal_iff, mem_graphSubmodule_iff]
    refine ⟨fun horth => funext fun i => ?_, fun hu v hv => ?_⟩
    · have hi := horth (Pi.single i 1, S *ᵥ Pi.single i 1) (by simp)
      simp only [darbouxForm_apply, single_dotProduct, one_mul, mulVec_single_one, sub_eq_zero]
        at hi
      change ∑ j, S i j * u.1 j = u.2 i
      rw [show u.2 i = ∑ j, u.1 j * S j i from hi]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, hsymm.apply j i]
    · rw [darbouxForm_apply, ← hu, ← hv, dotProduct_mulVec, (show v.1 ᵥ* S = S *ᵥ v.1 by rw [←
        mulVec_transpose, hsymm.eq]), dotProduct_comm (S *ᵥ v.1) u.1, sub_self]
/-- Every Lagrangian disjoint from `verticalFiber N F` is the graph of a symmetric matrix. -/
theorem exists_symm_of_disjoint {N : ℕ} {F : Type*} [Field F] {L : Submodule F ((Fin N → F) × (Fin N
    → F))} (hL : IsLagrangian (darbouxForm N F) L) (hdisj : Disjoint L (verticalFiber N F)) : ∃ S :
    Matrix (Fin N) (Fin N) F, S.IsSymm ∧ L = graphSubmodule S := by
  let proj : L →ₗ[F] (Fin N → F) := (LinearMap.fst F (Fin N → F) (Fin N → F)).comp L.subtype
  have hinj : Function.Injective proj := LinearMap.ker_eq_bot.mp (Submodule.eq_bot_iff _ |>.mpr fun
    x hx => Subtype.ext (Submodule.disjoint_def.mp hdisj x.1 x.2 hx))
  have htwo := hL.two_mul_finrank (isSymplecticForm_darbouxForm N F)
  simp only [finrank_prod, finrank_fin_fun] at htwo
  let e : L ≃ₗ[F] (Fin N → F) := LinearEquiv.ofBijective proj ⟨hinj, LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hinj).trans (by simp [(show
    finrank F L = N by omega)])))⟩
  let fLin := ((LinearMap.snd F (Fin N → F) (Fin N → F)).comp L.subtype).comp e.symm.toLinearMap
  let S : Matrix (Fin N) (Fin N) F := LinearMap.toMatrix' fLin
  have hL_eq : L = graphSubmodule S := Submodule.ext fun u => by
    rw [mem_graphSubmodule_iff]
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · rw [LinearMap.toMatrix'_mulVec]
      simp [fLin, show e.symm u.1 = ⟨u, hu⟩ from e.symm_apply_eq.mpr rfl]
    · have hx2 : (e.symm u.1).1.2 = S *ᵥ u.1 := (LinearMap.toMatrix'_mulVec fLin u.1).symm
      rw [Prod.ext (e.apply_symm_apply u.1).symm (hu.symm.trans hx2.symm)]
      exact (e.symm u.1).2
  exact ⟨S, (isLagrangian_graphSubmodule_iff S).mp (hL_eq ▸ hL), hL_eq⟩
/-- Darboux polarization: a transverse Lagrangian pair induces a symplectomorphism from Darboux. -/
theorem exists_darboux_equiv {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {ω : BilinForm F W} (hω : IsSymplecticForm ω) {X M : Submodule F W} (hX
    : IsLagrangian ω X) (hM : IsLagrangian ω M) (hdisj : Disjoint X M) : ∃ Φ : ((Fin (finrank F X) →
    F) × (Fin (finrank F X) → F)) ≃ₗ[F] W, (∀ u v, ω (Φ u) (Φ v) = darbouxForm (finrank F X) F u v)
    ∧ (verticalFiber (finrank F X) F).map Φ.toLinearMap = M := by
  classical
  let N := finrank F X
  let bX : Basis (Fin N) F X := finBasis F X
  let pairLin : M →ₗ[F] (X →ₗ[F] F) := ω.flip.compl₁₂ M.subtype X.subtype
  have hinj : Function.Injective pairLin := LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr
    fun m hm => Subtype.ext (Submodule.disjoint_def.mp hdisj m.1 (hX ▸ fun x hx =>
    LinearMap.congr_fun hm ⟨x, hx⟩) m.2))
  have hM_N : finrank F M = N := by linarith [hX.two_mul_finrank hω, hM.two_mul_finrank hω]
  let eM : M ≃ₗ[F] (X →ₗ[F] F) := LinearEquiv.ofBijective pairLin ⟨hinj, LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hinj).trans (by simp
    [Subspace.dual_finrank_eq, hM_N, N])))⟩
  let bM : Fin N → M := fun i => eM.symm (bX.dualBasis i)
  have hω_XM : ∀ i j, ω (bX i).1 (bM j).1 = if i = j then 1 else 0 := fun i j =>
    (LinearMap.congr_fun (eM.apply_symm_apply (bX.dualBasis j)) (bX i)).trans
    (bX.dualBasis_apply_self j i)
  have hω_MX : ∀ i j, ω (bM i).1 (bX j).1 = -(if j = i then (1 : F) else 0) := fun i j => by
    rw [← hω.1.neg_eq (bX j).1 (bM i).1, hω_XM j i]
  let ΦL : ((Fin N → F) × (Fin N → F)) →ₗ[F] W :=
    { toFun := fun u => (∑ i, u.1 i • (bX i).1) + (∑ i, u.2 i • (bM i).1),
      map_add' := fun _ _ => (by simp [add_smul, Finset.sum_add_distrib, add_add_add_comm]),
      map_smul' := fun _ _ => (by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply, smul_add]) }
  have hΦω : ∀ u v, ω (ΦL u) (ΦL v) = darbouxForm N F u v := fun u v => by
    simp only [ΦL, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, map_sum,
      LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, fun i j => hX.isIsotropic
      (bX j).2 (bX i).1 (bX i).2, fun i j => hM.isIsotropic (bM j).2 (bM i).1 (bM i).2, hω_XM,
      hω_MX, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, mul_neg,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_neg_distrib,
      darbouxForm_apply, dotProduct]
    rw [show ∑ x, v.2 x * u.1 x = ∑ x, u.1 x * v.2 x from Finset.sum_congr rfl fun _ _ => mul_comm _
      _]
    ring
  have hinjΦ : Function.Injective ΦL := LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun u
    hu => ((LinearMap.IsRefl.nondegenerate_iff_separatingLeft (isSymplecticForm_darbouxForm N
    F).1.isRefl).mp (isSymplecticForm_darbouxForm N F).2) u
      fun v => by rw [← hΦω u v, hu, map_zero, LinearMap.zero_apply])
  have hW_NN : finrank F W = N + N := by linarith [hX.two_mul_finrank hω]
  let Φ := LinearEquiv.ofBijective ΦL ⟨hinjΦ, LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hinjΦ).trans (by simp
    [hW_NN])))⟩
  refine ⟨Φ, hΦω, Submodule.ext fun w => ?_⟩
  simp only [Submodule.mem_map, verticalFiber, LinearMap.mem_ker, LinearMap.fst_apply,
    LinearEquiv.coe_coe]
  refine ⟨fun ⟨u, hu1, hwu⟩ => hwu ▸ ?_, fun hwM => ⟨(0, bX.dualBasis.repr (eM ⟨w, hwM⟩)), rfl, ?_⟩⟩
  · change (∑ i, u.1 i • (bX i).1) + (∑ i, u.2 i • (bM i).1) ∈ M
    simpa [hu1] using Submodule.sum_mem M fun i _ => M.smul_mem (u.2 i) (bM i).2
  · change (∑ i, (0 : F) • (bX i).1) + (∑ i, bX.dualBasis.repr (eM ⟨w, hwM⟩) i • (bM i).1) = w
    have hsumM : ∑ i, bX.dualBasis.repr (eM ⟨w, hwM⟩) i • bM i = ⟨w, hwM⟩ := eM.injective (by
      rw [map_sum]
      simp only [map_smul, bM, LinearEquiv.apply_symm_apply, Basis.sum_repr])
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsumM
end DarbouxPolarization
/-- Sylvester inertia signature `sigPos Q - sigNeg Q : ℤ` of a quadratic form. -/
noncomputable def sylvesterSig {F U : Type*} [CommRing F] [LinearOrder F] [AddCommGroup U] [Module F
    U] (Q : QuadraticForm F U) : ℤ := (sigPos Q : ℤ) - (sigNeg Q : ℤ)
/-- Negating a quadratic form negates its Sylvester signature. -/
@[scoped simp] theorem sylvesterSig_neg {F U : Type*} [CommRing F] [LinearOrder F] [AddCommGroup U]
    [Module F U] (Q : QuadraticForm F U) : sylvesterSig (-Q) = -sylvesterSig Q := by
  rw [sylvesterSig, sylvesterSig, sigPos_neg, sigNeg_neg, neg_sub]
/-- Isometric quadratic forms have identical Sylvester signatures. -/
theorem sylvesterSig_of_equiv {F U₁ U₂ : Type*} [CommRing F] [LinearOrder F] [AddCommGroup U₁]
    [Module F U₁] [AddCommGroup U₂] [Module F U₂] {Q₁ : QuadraticForm F U₁} {Q₂ : QuadraticForm F
    U₂} (h : QuadraticMap.Equivalent Q₁ Q₂) : sylvesterSig Q₁ = sylvesterSig Q₂ := by simp only
    [sylvesterSig, h.sigPos_eq, h.sigNeg_eq]
/-- Sylvester's inertia formula on a diagonal quadratic form `weightedSumSquares F w`. -/
theorem sylvesterSig_sumSquares {F ι : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Fintype ι] (w : ι → F) : sylvesterSig (weightedSumSquares F w) = ∑ i : ι, (if 0 < w i then (1 :
    ℤ) else if w i < 0 then -1 else 0) := by
  classical
  have ncard_eq : ∀ (P : F → Prop) [DecidablePred P], ({i : ι | P (w i)}.ncard : ℤ) = ∑ i : ι, if P
    (w i) then (1 : ℤ) else 0 := fun P _ => by
    rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones, (show (∑ _ ∈ {i : ι | P (w
      i)}.toFinset, (1 : ℕ)) = ∑ i : ι, if P (w i) then 1 else 0 by
      rw [← Finset.sum_filter]
      exact congrArg (Finset.sum · fun _ => 1) (Finset.ext fun _ => by simp))]
    push_cast
    exact Finset.sum_congr rfl fun i _ => if hi : P (w i) then by simp [hi] else by simp [hi]
  simp only [sylvesterSig, QuadraticForm.sigPos_weightedSumSquares,
    QuadraticForm.sigNeg_weightedSumSquares]
  rw [ncard_eq (0 < ·), ncard_eq (· < 0), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => if hp : 0 < w i then by simp [hp, not_lt.mpr hp.le]
    else if hn : w i < 0 then by simp [hp, hn] else by simp [hp, hn]
/-- Sylvester signature is additive under orthogonal direct sums `Q₁.prod Q₂`. -/
theorem sylvesterSig_prod {F U₁ U₂ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup U₁] [Module F U₁] [FiniteDimensional F U₁] [AddCommGroup U₂] [Module F U₂]
    [FiniteDimensional F U₂] (Q₁ : QuadraticForm F U₁) (Q₂ : QuadraticForm F U₂) : sylvesterSig
    (Q₁.prod Q₂) = sylvesterSig Q₁ + sylvesterSig Q₂ := by
  have inv2 : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  obtain ⟨w₁, e₁⟩ := Q₁.equivalent_weightedSumSquares
  obtain ⟨w₂, e₂⟩ := Q₂.equivalent_weightedSumSquares
  have e_sum : QuadraticMap.Equivalent ((weightedSumSquares F w₁).prod (weightedSumSquares F w₂))
    (weightedSumSquares F (Sum.elim w₁ w₂)) :=
    ⟨{ toFun := fun p => Sum.elim p.1 p.2, invFun := fun f => (f ∘ Sum.inl, f ∘ Sum.inr),
       left_inv := fun _ => rfl,
       right_inv := fun f => funext fun s => Sum.casesOn s (fun _ => rfl) (fun _ => rfl),
       map_add' := fun _ _ => funext fun s => Sum.casesOn s (fun _ => rfl) (fun _ => rfl),
       map_smul' := fun _ _ => funext fun s => Sum.casesOn s (fun _ => rfl) (fun _ => rfl),
       map_app' := fun _ => by
         simp [QuadraticMap.prod_apply, weightedSumSquares_apply, Fintype.sum_sum_type] }⟩
  rw [sylvesterSig_of_equiv e₁, sylvesterSig_of_equiv e₂, sylvesterSig_of_equiv
    ((QuadraticMap.Equivalent.prod e₁ e₂).trans e_sum), sylvesterSig_sumSquares,
    sylvesterSig_sumSquares, sylvesterSig_sumSquares, Fintype.sum_sum_type]
  rfl
/-- Scaling a quadratic form by a strictly positive scalar preserves its Sylvester signature. -/
theorem sylvesterSig_smul_pos {F U : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {c : F} (hc : 0 < c) (Q : QuadraticForm F
    U) : sylvesterSig (c • Q) = sylvesterSig Q := by
  have inv2 : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have ec : QuadraticMap.Equivalent (c • Q) (weightedSumSquares F (fun i => c * w i)) :=
    ⟨{ toLinearEquiv := e.toLinearEquiv, map_app' := fun u => by
         have hu := e.map_app u
         simp only [weightedSumSquares_apply, smul_apply, smul_eq_mul] at hu ⊢
         change ∑ i, c * w i * (e u i * e u i) = c * Q u
         rw [← hu, Finset.mul_sum]
         exact Finset.sum_congr rfl fun _ _ => by ring }⟩
  rw [sylvesterSig_of_equiv ⟨e⟩, sylvesterSig_of_equiv ec, sylvesterSig_sumSquares,
    sylvesterSig_sumSquares]
  exact Finset.sum_congr rfl fun i _ => by
    simp [mul_pos_iff_of_pos_left hc, mul_neg_iff, hc, not_lt.mpr hc.le]
/-- Metabolic vanishing: if `Z` is `Q`-isotropic and `Z^⊥ ≤ Z ⊔ Q.radical`, `sylvesterSig Q = 0`. -/
theorem sylvesterSig_metabolic {F U : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {Q : QuadraticForm F U} (Z : Submodule F
    U) (hiso : ∀ z ∈ Z, Q z = 0) (hcoiso : BilinForm.orthogonal Q.polarBilin Z ≤ Z ⊔ Q.radical) :
    sylvesterSig Q = 0 := by
  have inv2 : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let Z' := Z ⊔ Q.radical
  have hrefl : Q.polarBilin.IsRefl := fun x y hxy => (polar_comm Q y x).trans hxy
  have hiso' : ∀ z ∈ Z', Q z = 0 := fun z hz => by
    rcases Submodule.mem_sup.mp hz with ⟨z₀, hz₀, r, hr, rfl⟩
    rw [add_comm, (QuadraticMap.mem_radical_iff'.mp hr).2 z₀, hiso z₀ hz₀]
  have hZ_eq : BilinForm.orthogonal Q.polarBilin Z' = Z' := le_antisymm ((BilinForm.orthogonal_le
    le_sup_left).trans hcoiso) fun x hx y hy => by
      change polar Q y x = 0
      rw [polar, hiso' (y + x) (Z'.add_mem hy hx), hiso' y hy, hiso' x hx]
      ring
  have hdim := BilinForm.finrank_add_finrank_orthogonal hrefl Z'
  rw [hZ_eq, BilinForm.orthogonal_top_eq_ker hrefl, ← QuadraticMap.radical_eq_ker_polarBilin,
    inf_of_le_right le_sup_right] at hdim
  have hp_le := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) fun z h => by rw [hiso' z h]
  have hn_le : sigNeg Q + finrank F Z' ≤ finrank F U := by
    rw [← sigPos_neg]
    exact QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) fun z hz => by simp [hiso' z hz]
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  simp [sylvesterSig, (show sigPos Q = sigNeg Q by omega)]
/-- Kashiwara-Lion-Vergne ternary quadratic form `ω(x₁, x₂) + ω(x₂, x₃) + ω(x₃, x₁)`. -/
def kashiwaraQuad {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] (ω : BilinForm F W) (L₁
    L₂ L₃ : Submodule F W) : QuadraticForm F (L₁ × L₂ × L₃) :=
  let p₁ := L₁.subtype ∘ₗ LinearMap.fst F L₁ (L₂ × L₃)
  let p₂ := L₂.subtype ∘ₗ LinearMap.fst F L₂ L₃ ∘ₗ LinearMap.snd F L₁ (L₂ × L₃)
  let p₃ := L₃.subtype ∘ₗ LinearMap.snd F L₂ L₃ ∘ₗ LinearMap.snd F L₁ (L₂ × L₃)
  LinearMap.BilinMap.toQuadraticMap (ω.compl₁₂ p₁ p₂ + ω.compl₁₂ p₂ p₃ + ω.compl₁₂ p₃ p₁)
/-- Evaluation formula for `kashiwaraQuad`. -/
@[scoped simp] theorem kashiwaraQuad_apply {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W]
    (ω : BilinForm F W) (L₁ L₂ L₃ : Submodule F W) (x : L₁ × L₂ × L₃) : kashiwaraQuad ω L₁ L₂ L₃ x =
    ω x.1.1 x.2.1.1 + ω x.2.1.1 x.2.2.1 + ω x.2.2.1 x.1.1 := rfl
/-- The Lion-Vergne ternary Maslov index `sylvesterSig (kashiwaraQuad ω L₁ L₂ L₃)`. -/
noncomputable def maslovIndex {F W : Type*} [CommRing F] [LinearOrder F] [AddCommGroup W] [Module F
    W] (ω : BilinForm F W) (L₁ L₂ L₃ : Submodule F W) : ℤ := sylvesterSig (kashiwaraQuad ω L₁ L₂ L₃)
/-- Domain `{(x₁, x₃) ∈ L₁ × L₃ | x₁ + x₃ ∈ L₂}` for Demazure's middle-intersection form. -/
def demazureSub {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] (L₁ L₂ L₃ : Submodule F W)
    : Submodule F (L₁ × L₃) := L₂.comap ((L₁.subtype.comp (LinearMap.fst F L₁ L₃)) +
    (L₃.subtype.comp (LinearMap.snd F L₁ L₃)))
/-- Demazure's quadratic form `(x₁, x₃) ↦ ω(x₁, x₃)` on `demazureSub L₁ L₂ L₃`. -/
def demazureQuad {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] (ω : BilinForm F W) (L₁ L₂
    L₃ : Submodule F W) : QuadraticForm F (demazureSub L₁ L₂ L₃) :=
  let sub := (demazureSub L₁ L₂ L₃).subtype
  LinearMap.BilinMap.toQuadraticMap (ω.compl₁₂ (L₁.subtype ∘ₗ LinearMap.fst F L₁ L₃ ∘ₗ sub)
    (L₃.subtype ∘ₗ LinearMap.snd F L₁ L₃ ∘ₗ sub))
/-- Well-definedness of Demazure's middle-intersection form when `L₁` and `L₃` are isotropic. -/
theorem demazureQuad_wellDefined {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] {ω :
    BilinForm F W} (halt : ω.IsAlt) {L₁ L₂ L₃ : Submodule F W} (hL₁ : IsIsotropic ω L₁) (hL₃ :
    IsIsotropic ω L₃) {u v : demazureSub L₁ L₂ L₃} (hsum : u.1.1.1 + u.1.2.1 = v.1.1.1 + v.1.2.1) :
    demazureQuad ω L₁ L₂ L₃ u = demazureQuad ω L₁ L₂ L₃ v := by
  change ω u.1.1.1 u.1.2.1 = ω v.1.1.1 v.1.2.1
  let d : W := u.1.1.1 - v.1.1.1
  have hd3_eq : v.1.2.1 - u.1.2.1 = d := by
    simpa [d, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using (congrArg (fun z => z -
      v.1.1.1 - u.1.2.1) hsum).symm
  rw [show u.1.1.1 = v.1.1.1 + d from (add_sub_cancel v.1.1.1 u.1.1.1).symm, show u.1.2.1 = v.1.2.1
    - d from hd3_eq ▸ (sub_sub_cancel v.1.2.1 u.1.2.1).symm]
  simp only [map_add, LinearMap.add_apply, map_sub]
  rw [hL₁ (L₁.sub_mem u.1.1.2 v.1.1.2) v.1.1.1 v.1.1.2, neg_eq_zero.mp ((halt.neg_eq d
    v.1.2.1).trans (hL₃ (hd3_eq ▸ L₃.sub_mem v.1.2.2 u.1.2.2) v.1.2.1 v.1.2.2)), halt.self_eq_zero]
  ring
/-- Metabolic equivalence between Kashiwara's ternary form and Demazure's form on a Lagrangian. -/
theorem maslovIndex_eq_demazure {F W : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {ω : BilinForm F W} (hω : IsSymplecticForm
    ω) {L₁ : Submodule F W} (hL₁ : IsLagrangian ω L₁) (L₂ L₃ : Submodule F W) : maslovIndex ω L₁ L₂
    L₃ = sylvesterSig (demazureQuad ω L₁ L₂ L₃) := by
  have inv2 : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let Qtot := (kashiwaraQuad ω L₁ L₂ L₃).prod (-demazureQuad ω L₁ L₂ L₃)
  let emb : (L₁ × demazureSub L₁ L₂ L₃) →ₗ[F] ((L₁ × L₂ × L₃) × demazureSub L₁ L₂ L₃) :=
    { toFun := fun p => ((p.1, ⟨p.2.1.1.1 + p.2.1.2.1, p.2.2⟩, p.2.1.2), p.2),
      map_add' := fun _ _ => Prod.ext (Prod.ext rfl (Prod.ext (Subtype.ext (by simp [add_left_comm,
        add_comm])) rfl)) rfl,
      map_smul' := fun _ _ => Prod.ext (Prod.ext rfl
        (Prod.ext (Subtype.ext (by simp [smul_add])) rfl)) rfl }
  let Z₀ := LinearMap.range emb
  have hZ₀_iso : ∀ z ∈ Z₀, Qtot z = 0 := by
    rintro _ ⟨⟨x₁, u⟩, rfl⟩
    simp only [Qtot, QuadraticMap.prod_apply, neg_apply, kashiwaraQuad_apply, demazureQuad,
      LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearMap.fst_apply, LinearMap.snd_apply, emb, LinearMap.coe_mk,
      AddHom.coe_mk, map_add, LinearMap.add_apply]
    linarith [hL₁.isIsotropic u.1.1.2 x₁.1 x₁.2, hω.1.self_eq_zero u.1.2.1, (hω.1.neg_eq x₁.1
      u.1.2.1).symm]
  have hZ_coiso : BilinForm.orthogonal Qtot.polarBilin Z₀ ≤ Z₀ ⊔ Qtot.radical := fun p hp => by
    have hdiff_L1 : p.1.2.1.1 - p.1.2.2.1 ∈ L₁ := by
      suffices horth : p.1.2.1.1 - p.1.2.2.1 ∈ ω.orthogonal L₁ by rwa [hL₁] at horth
      intro x₁ hx₁
      have htest : polar Qtot (emb (⟨x₁, hx₁⟩, 0)) p = 0 := hp (emb (⟨x₁, hx₁⟩, 0)) ⟨(⟨x₁, hx₁⟩, 0),
        rfl⟩
      rw [show emb (⟨x₁, hx₁⟩, 0) = ((⟨x₁, hx₁⟩, 0, 0), 0) from Prod.ext (Prod.ext rfl (Prod.ext
        (Subtype.ext (by simp [emb])) rfl)) rfl] at htest
      simp only [polar, Qtot, QuadraticMap.prod_apply, neg_apply, Prod.fst_add, Prod.snd_add,
        zero_add, map_zero, add_zero, kashiwaraQuad_apply, Submodule.coe_add, ZeroMemClass.coe_zero,
        map_add, LinearMap.add_apply, LinearMap.zero_apply] at htest
      rw [map_sub]
      linarith [hL₁.isIsotropic hx₁ p.1.1.1 p.1.1.2, (hω.1.neg_eq x₁ p.1.2.2.1).symm]
    let w : demazureSub L₁ L₂ L₃ := ⟨(⟨p.1.2.1.1 - p.1.2.2.1, hdiff_L1⟩, p.1.2.2), by
      change (p.1.2.1.1 - p.1.2.2.1) + p.1.2.2.1 ∈ L₂
      simp [sub_add_cancel]⟩
    let zw := emb (p.1.1, w)
    have hzw_fst : zw.1 = p.1 := Prod.ext rfl (Prod.ext (Subtype.ext (sub_add_cancel _ _)) rfl)
    have hp_sub : p - zw ∈ BilinForm.orthogonal Qtot.polarBilin Z₀ := (BilinForm.orthogonal
      Qtot.polarBilin Z₀).sub_mem hp fun z hz => by
      change polar Qtot z zw = 0
      rw [polar, hZ₀_iso (z + zw) (Z₀.add_mem hz ⟨(p.1.1, w), rfl⟩), hZ₀_iso z hz, hZ₀_iso zw
        ⟨(p.1.1, w), rfl⟩]
      ring
    have hrad : p - zw ∈ Qtot.radical := by
      rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker]
      refine LinearMap.ext fun q => ?_
      change polar Qtot (p - zw) q = 0
      have hu : polar Qtot (emb (0, q.2)) (p - zw) = 0 := hp_sub (emb (0, q.2)) ⟨(0, q.2), rfl⟩
      rw [(show p - zw = (0, p.2 - w) from Prod.ext (by simp [hzw_fst]) rfl)] at hu ⊢
      simp only [polar, Qtot, QuadraticMap.prod_apply, neg_apply, Prod.fst_add, Prod.snd_add, show
        (emb (0, q.2)).2 = q.2 from rfl, add_zero, zero_add, map_zero, add_comm (p.2 - w) q.2]
        at hu ⊢
      linarith
    exact (show p = zw + (p - zw) by abel) ▸ Submodule.add_mem_sup ⟨(p.1.1, w), rfl⟩ hrad
  have hzero := sylvesterSig_metabolic (Q := Qtot) Z₀ hZ₀_iso hZ_coiso
  rw [sylvesterSig_prod, sylvesterSig_neg] at hzero
  exact sub_eq_zero.mp hzero
section CoreMaslovTheorems
open Matrix
/-- Swapping the first two submodules negates the Maslov index under an alternating form. -/
theorem maslovIndex_swap12 {F W : Type*} [CommRing F] [LinearOrder F] [AddCommGroup W] [Module F W]
    {ω : BilinForm F W} (halt : ω.IsAlt) (L₁ L₂ L₃ : Submodule F W) : maslovIndex ω L₂ L₁ L₃ =
    -maslovIndex ω L₁ L₂ L₃ := by
  have eqv : QuadraticMap.Equivalent (kashiwaraQuad ω L₂ L₁ L₃) (-kashiwaraQuad ω L₁ L₂ L₃) :=
    ⟨{ toFun := fun x => (x.2.1, x.1, x.2.2), invFun := fun y => (y.2.1, y.1, y.2.2),
       left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl, map_app' := fun x => by
         simp only [neg_apply, kashiwaraQuad_apply]
         rw [(halt.neg_eq x.2.1.1 x.1.1).symm, (halt.neg_eq x.2.2.1 x.2.1.1).symm, (halt.neg_eq
           x.1.1 x.2.2.1).symm]
         ring }⟩
  rw [maslovIndex, sylvesterSig_of_equiv eqv, sylvesterSig_neg, ← maslovIndex]
/-- Cyclic permutation preserves the Maslov index. -/
theorem maslovIndex_cyclic {F W : Type*} [CommRing F] [LinearOrder F] [AddCommGroup W] [Module F W]
    (ω : BilinForm F W) (L₁ L₂ L₃ : Submodule F W) : maslovIndex ω L₂ L₃ L₁ = maslovIndex ω L₁ L₂ L₃
    :=
  sylvesterSig_of_equiv
    ⟨{ toFun := fun x => (x.2.2, x.1, x.2.1), invFun := fun y => (y.2.1, y.2.2, y.1),
       left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl, map_app' := fun _ => by
         simp only [kashiwaraQuad_apply, add_comm, add_left_comm] }⟩
/-- Swapping the second and third submodules negates the Maslov index under an alternating form. -/
theorem maslovIndex_swap23 {F W : Type*} [CommRing F] [LinearOrder F] [AddCommGroup W] [Module F W]
    {ω : BilinForm F W} (halt : ω.IsAlt) (L₁ L₂ L₃ : Submodule F W) : maslovIndex ω L₁ L₃ L₂ =
    -maslovIndex ω L₁ L₂ L₃ := (maslovIndex_cyclic _ _ _ _).trans (maslovIndex_swap12 halt _ _ _)
/-- Swapping the first and third submodules negates the Maslov index under an alternating form. -/
theorem maslovIndex_swap13 {F W : Type*} [CommRing F] [LinearOrder F] [AddCommGroup W] [Module F W]
    {ω : BilinForm F W} (halt : ω.IsAlt) (L₁ L₂ L₃ : Submodule F W) : maslovIndex ω L₃ L₂ L₁ =
    -maslovIndex ω L₁ L₂ L₃ := (maslovIndex_cyclic _ _ _ _).symm.trans (maslovIndex_swap12 halt _ _
    _)
/-- The Maslov index vanishes whenever two arguments coincide under an alternating form. -/
@[scoped simp] theorem maslovIndex_self_left {F W : Type*} [CommRing F] [LinearOrder F]
    [AddCommGroup W] [Module F W] {ω : BilinForm F W} (halt : ω.IsAlt) (L M : Submodule F W) :
    maslovIndex ω L L M = 0 := by linarith [maslovIndex_swap12 halt L L M]
/-- Symplectomorphism invariance of the Maslov index. -/
theorem maslovIndex_map {F W₁ W₂ : Type*} [CommRing F] [LinearOrder F] [AddCommGroup W₁] [Module F
    W₁] [AddCommGroup W₂] [Module F W₂] {ω₁ : BilinForm F W₁} {ω₂ : BilinForm F W₂} (e : W₁ ≃ₗ[F]
    W₂) (he : ∀ x y, ω₂ (e x) (e y) = ω₁ x y) (L₁ L₂ L₃ : Submodule F W₁) : maslovIndex ω₂ (L₁.map
    e.toLinearMap) (L₂.map e.toLinearMap) (L₃.map e.toLinearMap) = maslovIndex ω₁ L₁ L₂ L₃ :=
  (sylvesterSig_of_equiv
    ⟨{ toLinearEquiv := (L₁.equivMapOfInjective e.toLinearMap e.injective).prodCongr
         ((L₂.equivMapOfInjective e.toLinearMap e.injective).prodCongr (L₃.equivMapOfInjective
         e.toLinearMap e.injective)),
       map_app' := fun x => by
         change ω₂ (e x.1.1) (e x.2.1.1) + ω₂ (e x.2.1.1) (e x.2.2.1) + ω₂ (e x.2.2.1) (e x.1.1) = _
         simp only [kashiwaraQuad_apply, he] }⟩).symm
/-- Direct-sum bilinear form `(ω₁ ⊕ ω₂)((u₁, u₂), (v₁, v₂)) = ω₁(u₁, v₁) + ω₂(u₂, v₂)`. -/
def directSumForm {F W₁ W₂ : Type*} [CommRing F] [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂]
    [Module F W₂] (ω₁ : BilinForm F W₁) (ω₂ : BilinForm F W₂) : BilinForm F (W₁ × W₂) := ω₁.compl₁₂
    (LinearMap.fst F W₁ W₂) (LinearMap.fst F W₁ W₂) + ω₂.compl₁₂ (LinearMap.snd F W₁ W₂)
    (LinearMap.snd F W₁ W₂)
/-- Additivity of the Maslov index under symplectic direct sums. -/
theorem maslovIndex_directSum {F W₁ W₂ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup W₁] [Module F W₁] [FiniteDimensional F W₁] [AddCommGroup W₂] [Module F W₂]
    [FiniteDimensional F W₂] (ω₁ : BilinForm F W₁) (ω₂ : BilinForm F W₂) (L₁ L₂ L₃ : Submodule F W₁)
    (M₁ M₂ M₃ : Submodule F W₂) : maslovIndex (directSumForm ω₁ ω₂) (L₁.prod M₁) (L₂.prod M₂)
    (L₃.prod M₃) = maslovIndex ω₁ L₁ L₂ L₃ + maslovIndex ω₂ M₁ M₂ M₃ := by
  have eqv : QuadraticMap.Equivalent (kashiwaraQuad (directSumForm ω₁ ω₂) (L₁.prod M₁) (L₂.prod M₂)
    (L₃.prod M₃)) ((kashiwaraQuad ω₁ L₁ L₂ L₃).prod (kashiwaraQuad ω₂ M₁ M₂ M₃)) :=
    ⟨{ toFun := fun z => (((⟨z.1.1.1, z.1.2.1⟩, ⟨z.2.1.1.1, z.2.1.2.1⟩, ⟨z.2.2.1.1, z.2.2.2.1⟩),
         (⟨z.1.1.2, z.1.2.2⟩, ⟨z.2.1.1.2, z.2.1.2.2⟩, ⟨z.2.2.1.2, z.2.2.2.2⟩))),
       invFun := fun p => (⟨(p.1.1.1, p.2.1.1), ⟨p.1.1.2, p.2.1.2⟩⟩, ⟨(p.1.2.1.1, p.2.2.1.1),
         ⟨p.1.2.1.2, p.2.2.1.2⟩⟩, ⟨(p.1.2.2.1, p.2.2.2.1), ⟨p.1.2.2.2, p.2.2.2.2⟩⟩),
       left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl, map_app' := fun _ => by
         simp only [QuadraticMap.prod_apply, kashiwaraQuad_apply, directSumForm,
           LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.fst_apply, LinearMap.snd_apply]
         ring }⟩
  rw [maslovIndex, sylvesterSig_of_equiv eqv, sylvesterSig_prod, ← maslovIndex, ← maslovIndex]
/-- Quadratic form `x ↦ x ⬝ᵥ (S *ᵥ x)` associated to a square matrix `S`. -/
def matrixQuad {N : ℕ} {F : Type*} [CommRing F] (S : Matrix (Fin N) (Fin N) F) : QuadraticForm F
    (Fin N → F) := LinearMap.BilinMap.toQuadraticMap S.toBilin'
@[simp] private theorem matrixQuad_apply {N : ℕ} {F : Type*} [CommRing F] (S : Matrix (Fin N) (Fin
    N) F) (x : Fin N → F) : matrixQuad S x = x ⬝ᵥ (S *ᵥ x) := by simp [matrixQuad, toBilin'_apply']
private def gEquiv {N : ℕ} {F : Type*} [CommRing F] (S : Matrix (Fin N) (Fin N) F) : (Fin N → F)
    ≃ₗ[F] graphSubmodule S :=
  { toFun := fun x => ⟨(x, S *ᵥ x), (by simp)⟩, invFun := fun u => u.1.1, left_inv := fun _ => rfl,
    right_inv := fun u => Subtype.ext (Prod.ext rfl (mem_graphSubmodule_iff.mp u.2)),
    map_add' := fun x y => Subtype.ext (Prod.ext rfl (mulVec_add S x y)),
    map_smul' := fun c x => Subtype.ext (Prod.ext rfl (mulVec_smul S c x)) }
private theorem symm_dot {N : ℕ} {F : Type*} [CommRing F] {A : Matrix (Fin N) (Fin N) F} (hA :
    A.IsSymm) (u v : Fin N → F) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
/-- Unconditional graph-vertical Maslov formula `τ(L(S₁), L(S₂), M_∞) = sig(S₂ - S₁)`. -/
theorem maslovIndex_graph_vertical {N : ℕ} {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (S₁ S₂ : Matrix (Fin N) (Fin N) F) : maslovIndex (darbouxForm N F)
    (graphSubmodule S₁) (graphSubmodule S₂) (verticalFiber N F) = sylvesterSig (matrixQuad (S₂ -
    S₁)) := by
  rw [maslovIndex_cyclic _ (verticalFiber N F), maslovIndex_eq_demazure
    (isSymplecticForm_darbouxForm N F) (isLagrangian_verticalFiber N F)]
  have eqv : QuadraticMap.Equivalent (matrixQuad (S₂ - S₁)) (demazureQuad (darbouxForm N F)
    (verticalFiber N F) (graphSubmodule S₁) (graphSubmodule S₂)) :=
    ⟨{ toFun := fun x => ⟨(⟨(0, (S₁ - S₂) *ᵥ x), rfl⟩, ⟨(x, S₂ *ᵥ x), (by simp)⟩), (by simp
         [demazureSub, sub_mulVec])⟩, invFun := fun q => q.1.2.1.1, left_inv := fun _ => rfl,
       right_inv := fun q => by
         have hv : q.1.1.1.1 = 0 := q.1.1.2
         have hg2 : S₂ *ᵥ q.1.2.1.1 = q.1.2.1.2 := mem_graphSubmodule_iff.mp q.1.2.2
         have hg1 : S₁ *ᵥ (q.1.1.1.1 + q.1.2.1.1) = q.1.1.1.2 + q.1.2.1.2 :=
           mem_graphSubmodule_iff.mp q.2
         rw [hv, zero_add, ← hg2] at hg1
         exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hv.symm (by
           dsimp
           rw [sub_mulVec, hg1, add_sub_cancel_right]))) (Subtype.ext (Prod.ext rfl hg2))),
       map_add' := fun x y => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (add_zero 0).symm
         (mulVec_add _ x y))) (Subtype.ext (Prod.ext rfl (mulVec_add S₂ x y)))),
       map_smul' := fun c x => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (smul_zero c).symm
         (mulVec_smul _ c x))) (Subtype.ext (Prod.ext rfl (mulVec_smul S₂ c x)))),
       map_app' := fun x => by simp [demazureQuad, darbouxForm_apply, sub_mulVec] }⟩
  exact (sylvesterSig_of_equiv eqv).symm
/-- Unconditional three-graph Maslov signature formula for symmetric matrices `S₁, S₂, S₃`. -/
theorem maslovIndex_graphTriple {N : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing
    F] {S₁ S₂ S₃ : Matrix (Fin N) (Fin N) F} (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm) (hS₃ : S₃.IsSymm) :
    maslovIndex (darbouxForm N F) (graphSubmodule S₁) (graphSubmodule S₂) (graphSubmodule S₃) =
    sylvesterSig (matrixQuad (S₂ - S₁)) + sylvesterSig (matrixQuad (S₃ - S₂)) - sylvesterSig
    (matrixQuad (S₃ - S₁)) := by
  let A := S₂ - S₁
  let B := S₃ - S₂
  have h2 : ∀ x y : Fin N → F, y = x + x → (2 : F)⁻¹ • y = x := fun x _ h => by
    rw [h, ← two_smul F x, inv_smul_smul₀ two_ne_zero]
  let lin3 : (((Fin N → F) × (Fin N → F)) × (Fin N → F)) ≃ₗ[F] ((Fin N → F) × (Fin N → F) × (Fin N →
    F)) :=
    { toFun := fun p => (p.1.1 + p.2, p.1.1 + p.1.2, p.1.2 + p.2),
      invFun := fun q => (((2 : F)⁻¹ • (q.1 + q.2.1 - q.2.2), (2 : F)⁻¹ • (-q.1 + q.2.1 + q.2.2)),
        (2 : F)⁻¹ • (q.1 - q.2.1 + q.2.2)),
      left_inv := fun _ => Prod.ext (Prod.ext (h2 _ _ (by ring)) (h2 _ _ (by ring))) (h2 _ _ (by
        ring)),
      right_inv := fun _ => Prod.ext ((smul_add _ _ _).symm.trans (h2 _ _ (by ring))) (Prod.ext
        ((smul_add _ _ _).symm.trans (h2 _ _ (by ring))) ((smul_add _ _ _).symm.trans (h2 _ _ (by
        ring)))),
      map_add' := fun p q => Prod.ext (add_add_add_comm p.1.1 q.1.1 p.2 q.2) (Prod.ext
        (add_add_add_comm p.1.1 q.1.1 p.1.2 q.1.2) (add_add_add_comm p.1.2 q.1.2 p.2 q.2)),
      map_smul' := fun c p => Prod.ext (smul_add c p.1.1 p.2).symm
        (Prod.ext (smul_add c p.1.1 p.1.2).symm (smul_add c p.1.2 p.2).symm) }
  have eqv : QuadraticMap.Equivalent (((matrixQuad A).prod (matrixQuad B)).prod (-matrixQuad (A +
    B))) (kashiwaraQuad (darbouxForm N F) (graphSubmodule S₁) (graphSubmodule S₂) (graphSubmodule
    S₃)) :=
    ⟨{ toLinearEquiv := lin3.trans ((gEquiv S₁).prodCongr ((gEquiv S₂).prodCongr (gEquiv S₃))),
       map_app' := fun ⟨⟨u, v⟩, w⟩ => by
         simp only [kashiwaraQuad_apply, darbouxForm_apply, QuadraticMap.prod_apply, neg_apply,
           matrixQuad_apply]
         change ((u + w) ⬝ᵥ (S₂ *ᵥ (u + v)) - (u + v) ⬝ᵥ (S₁ *ᵥ (u + w))) + ((u + v) ⬝ᵥ (S₃ *ᵥ (v +
           w)) - (v + w) ⬝ᵥ (S₂ *ᵥ (u + v))) + ((v + w) ⬝ᵥ (S₁ *ᵥ (u + w)) - (u + w) ⬝ᵥ (S₃ *ᵥ (v +
           w))) = u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (B *ᵥ v) + -(w ⬝ᵥ ((A + B) *ᵥ w))
         rw [symm_dot hS₁ (u + v) (u + w), symm_dot hS₂ (v + w) (u + v), symm_dot hS₁ (v + w) (u +
           w), ← dotProduct_sub, ← sub_mulVec, ← dotProduct_sub, ← sub_mulVec, ← dotProduct_sub, ←
           sub_mulVec, (show S₁ - S₃ = -(A + B) by simp [A, B]), neg_mulVec, dotProduct_neg]
         simp only [add_mulVec, mulVec_add, add_dotProduct, dotProduct_add]
         linarith [symm_dot (hS₂.sub hS₁) w u, symm_dot (hS₂.sub hS₁) w v,
           symm_dot (hS₃.sub hS₂) u v, symm_dot (hS₃.sub hS₂) w v] }⟩
  rw [maslovIndex, ← sylvesterSig_of_equiv eqv, sylvesterSig_prod, sylvesterSig_prod,
    sylvesterSig_neg, (show S₃ - S₁ = A + B by simp [A, B])]
  ring
private theorem darboux_fam {F W : Type*} [Field F] [CharZero F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {ω : BilinForm F W} (hω : IsSymplecticForm ω) {k : ℕ} (fam : Fin k →
    Submodule F W) (hfam : ∀ i, IsLagrangian ω (fam i)) : ∃ (N : ℕ) (Φ : ((Fin N → F) × (Fin N → F))
    ≃ₗ[F] W) (S : Fin k → Matrix (Fin N) (Fin N) F), 2 * N = finrank F W ∧ (∀ u v, ω (Φ u) (Φ v) =
    darbouxForm N F u v) ∧ (∀ i, (S i).IsSymm ∧ fam i = (graphSubmodule (S i)).map Φ.toLinearMap) :=
    by
  obtain ⟨M, hM, hdisjM⟩ := exists_transverse_lagrangian hω fam hfam
  obtain ⟨X, hX, hdisjMX⟩ := exists_transverse_lagrangian hω ![M] (Fin.cases hM fun i =>
    (Nat.not_lt_zero _ i.2).elim)
  obtain ⟨Φ, hΦ, hΦM⟩ := exists_darboux_equiv hω hX hM (hdisjMX 0).symm
  have pull_one : ∀ i : Fin k, ∃ Si : Matrix (Fin (finrank F X)) (Fin (finrank F X)) F, Si.IsSymm ∧
    fam i = (graphSubmodule Si).map Φ.toLinearMap := fun i => by
    have hLp : IsLagrangian (darbouxForm (finrank F X) F) ((fam i).map Φ.symm.toLinearMap) :=
      Submodule.ext fun u => by
        simp only [BilinForm.mem_orthogonal_iff, Submodule.mem_map, LinearEquiv.coe_coe]
        refine ⟨fun horth => ⟨Φ u, ?_, Φ.symm_apply_apply u⟩, ?_⟩
        · rw [← hfam i, BilinForm.mem_orthogonal_iff]
          intro y hy
          have h1 := horth (Φ.symm y) ⟨y, hy, rfl⟩
          rwa [← hΦ, Φ.apply_symm_apply] at h1
        · rintro ⟨w, hwL, rfl⟩ v ⟨y, hyL, rfl⟩
          rw [← hΦ, Φ.apply_symm_apply, Φ.apply_symm_apply]
          exact ((hfam i).symm ▸ hwL) y hyL
    have hd_vert : Disjoint ((fam i).map Φ.symm.toLinearMap) (verticalFiber (finrank F X) F) :=
      Submodule.disjoint_def.mpr fun u ⟨w, hwL, hwu⟩ huv => hwu ▸ by
        simp [Submodule.disjoint_def.mp (hdisjM i) w hwL (hΦM ▸ ⟨Φ.symm w, hwu.symm ▸ huv,
          Φ.apply_symm_apply w⟩)]
    obtain ⟨Si, hSi, hSi_eq⟩ := exists_symm_of_disjoint hLp hd_vert
    exact ⟨Si, hSi, Submodule.ext fun w => by
      simp only [← hSi_eq, Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun hw => ⟨Φ.symm w, ⟨w, hw, rfl⟩, Φ.apply_symm_apply w⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, h⟩ => h ▸ by simpa using hy⟩⟩
  choose S hS using pull_one
  exact ⟨finrank F X, Φ, S, hX.two_mul_finrank hω, hΦ, hS⟩
/-- Lion-Vergne four-Lagrangian chain cocycle theorem (Theorem 1.6.11). -/
theorem maslovIndex_chain_cocycle {F W : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {ω : BilinForm F W} (hω : IsSymplecticForm
    ω) {L₁ L₂ L₃ L₄ : Submodule F W} (hL₁ : IsLagrangian ω L₁) (hL₂ : IsLagrangian ω L₂) (hL₃ :
    IsLagrangian ω L₃) (hL₄ : IsLagrangian ω L₄) : maslovIndex ω L₁ L₂ L₃ - maslovIndex ω L₁ L₂ L₄ +
    maslovIndex ω L₁ L₃ L₄ - maslovIndex ω L₂ L₃ L₄ = 0 := by
  obtain ⟨N, Φ, S, _, hΦ, hS⟩ := darboux_fam hω ![L₁, L₂, L₃, L₄] (Fin.cases hL₁ (Fin.cases hL₂
    (Fin.cases hL₃ (Fin.cases hL₄ fun i => (Nat.not_lt_zero _ i.2).elim))))
  rw [show L₁ = _ from (hS 0).2, show L₂ = _ from (hS 1).2, show L₃ = _ from (hS 2).2, show L₄ = _
    from (hS 3).2, maslovIndex_map Φ hΦ, maslovIndex_map Φ hΦ, maslovIndex_map Φ hΦ, maslovIndex_map
    Φ hΦ]
  rw [maslovIndex_graphTriple (hS 0).1 (hS 1).1 (hS 2).1, maslovIndex_graphTriple (hS 0).1 (hS 1).1
    (hS 3).1, maslovIndex_graphTriple (hS 0).1 (hS 2).1 (hS 3).1, maslovIndex_graphTriple (hS 1).1
    (hS 2).1 (hS 3).1]
  ring
private theorem rad_sub_fr {N : ℕ} {F : Type*} [Field F] [CharZero F] {S₁ S₂ : Matrix (Fin N) (Fin
    N) F} (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm) : finrank F (matrixQuad (S₂ - S₁)).radical = finrank F
    ↥(graphSubmodule S₁ ⊓ graphSubmodule S₂) := by
  have inv2 : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let D := S₂ - S₁
  have hsymm : ∀ x y, x ⬝ᵥ (D *ᵥ y) = y ⬝ᵥ (D *ᵥ x) := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hS₂.sub hS₁).eq, dotProduct_comm]
  have hpol : ∀ x y, polar (matrixQuad D) x y = 2 * (y ⬝ᵥ (D *ᵥ x)) := fun x y => by
    simp only [polar, matrixQuad_apply, add_dotProduct, dotProduct_add, mulVec_add, hsymm x y]
    ring
  have hrad_eq : (matrixQuad D).radical = LinearMap.ker D.mulVecLin := by
    rw [QuadraticMap.radical_eq_ker_polarBilin]
    ext x
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, polarBilin_apply_apply,
      hpol, mul_eq_zero, two_ne_zero, false_or]
    exact ⟨fun h => funext fun i => by simpa [single_dotProduct] using h (Pi.single i 1),
      fun hx y => by rw [show D *ᵥ x = 0 from hx, dotProduct_zero]⟩
  rw [hrad_eq]
  exact (LinearEquiv.symm
    { toFun := fun u : ↥(graphSubmodule S₁ ⊓ graphSubmodule S₂) => ⟨u.1.1, (by simp [D,
        mem_graphSubmodule_iff.mp u.2.1, mem_graphSubmodule_iff.mp u.2.2])⟩,
      invFun := fun x : ↥(LinearMap.ker D.mulVecLin) => ⟨(x.1, S₁ *ᵥ x.1), ⟨(by simp),
        mem_graphSubmodule_iff.mpr (sub_eq_zero.mp ((sub_mulVec S₂ S₁ x.1).symm.trans x.2))⟩⟩,
      left_inv := fun u => Subtype.ext (Prod.ext rfl (mem_graphSubmodule_iff.mp u.2.1)),
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    ).finrank_eq
/-- Lion-Vergne parity congruence modulo `2` for arbitrary Lagrangian triples. -/
theorem maslovIndex_parity {F W : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {ω : BilinForm F W} (hω : IsSymplecticForm
    ω) {L₁ L₂ L₃ : Submodule F W} (hL₁ : IsLagrangian ω L₁) (hL₂ : IsLagrangian ω L₂) (hL₃ :
    IsLagrangian ω L₃) : Even (maslovIndex ω L₁ L₂ L₃ - ((finrank F L₁ : ℤ) - (finrank F ↥(L₁ ⊓ L₂)
    : ℤ) - (finrank F ↥(L₂ ⊓ L₃) : ℤ) - (finrank F ↥(L₃ ⊓ L₁) : ℤ))) := by
  obtain ⟨N, Φ, S, h2N, hΦ, hS⟩ := darboux_fam hω ![L₁, L₂, L₃] (Fin.cases hL₁ (Fin.cases hL₂
    (Fin.cases hL₃ fun i => (Nat.not_lt_zero _ i.2).elim)))
  have h2L1 := hL₁.two_mul_finrank hω
  have inf_fr : ∀ A B : Submodule F ((Fin N → F) × (Fin N → F)), finrank F ↥(A.map Φ.toLinearMap ⊓
    B.map Φ.toLinearMap) = finrank F ↥(A ⊓ B) := fun A B => by
    rw [← Submodule.map_inf Φ.toLinearMap Φ.injective]
    exact ((A ⊓ B).equivMapOfInjective Φ.toLinearMap Φ.injective).symm.finrank_eq
  have htau : maslovIndex ω L₁ L₂ L₃ = sylvesterSig (matrixQuad (S 1 - S 0)) + sylvesterSig
    (matrixQuad (S 2 - S 1)) - sylvesterSig (matrixQuad (S 2 - S 0)) := by
    rw [show L₁ = _ from (hS 0).2, show L₂ = _ from (hS 1).2, show L₃ = _ from (hS 2).2,
      maslovIndex_map Φ hΦ, maslovIndex_graphTriple (hS 0).1 (hS 1).1 (hS 2).1]
  have hrad : ∀ i j, sigPos (matrixQuad (S j - S i)) + sigNeg (matrixQuad (S j - S i)) + finrank F
    ↥((![L₁, L₂, L₃] i) ⊓ (![L₁, L₂, L₃] j)) = N := fun i j => by
    have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := matrixQuad (S j - S i))
    rwa [finrank_fin_fun, rad_sub_fr (hS i).1 (hS j).1, ← inf_fr, ← (hS i).2, ← (hS j).2] at h
  have hs12 : _ + _ + finrank F ↥(L₁ ⊓ L₂) = N := hrad 0 1
  have hs23 : _ + _ + finrank F ↥(L₂ ⊓ L₃) = N := hrad 1 2
  have hs31 : _ + _ + finrank F ↥(L₃ ⊓ L₁) = N := inf_comm L₁ L₃ ▸ hrad 0 2
  simp only [htau, sylvesterSig]
  exact ⟨(finrank F ↥(L₃ ⊓ L₁) : ℤ) - (sigNeg (matrixQuad (S 1 - S 0)) : ℤ) -
    (sigNeg (matrixQuad (S 2 - S 1)) : ℤ) + (sigNeg (matrixQuad (S 2 - S 0)) : ℤ), by omega⟩
/-- Sharpness counterexample: a non-isotropic fourth submodule violates the 4-term cocycle law. -/
theorem nonIsotropic_not_cocycle : ∃ (L₁ L₂ L₃ U₄ : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ))),
    IsLagrangian (darbouxForm 2 ℚ) L₁ ∧ IsLagrangian (darbouxForm 2 ℚ) L₂ ∧ IsLagrangian
    (darbouxForm 2 ℚ) L₃ ∧ ¬ IsIsotropic (darbouxForm 2 ℚ) U₄ ∧ maslovIndex (darbouxForm 2 ℚ) L₁ L₂
    L₃ - maslovIndex (darbouxForm 2 ℚ) L₁ L₂ U₄ + maslovIndex (darbouxForm 2 ℚ) L₁ L₃ U₄ -
    maslovIndex (darbouxForm 2 ℚ) L₂ L₃ U₄ ≠ 0 := by
  let hω := isSymplecticForm_darbouxForm 2 ℚ
  let S₂ : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![(1 : ℚ), 2]
  have hL₂ := (isLagrangian_graphSubmodule_iff S₂).mpr (isSymm_diagonal _)
  have hL₃ := isLagrangian_verticalFiber 2 ℚ
  have hnot_iso : ¬ IsIsotropic (darbouxForm 2 ℚ) ⊤ := fun htop => by
    rw [IsIsotropic, BilinForm.orthogonal_top_eq_bot hω.2] at htop
    have hmem : (Pi.single (0 : Fin 2) (1 : ℚ), (0 : Fin 2 → ℚ)) ∈ (⊥ : Submodule ℚ ((Fin 2 → ℚ) ×
      (Fin 2 → ℚ))) := htop Submodule.mem_top
    rw [Submodule.mem_bot, Prod.mk_eq_zero] at hmem
    exact (one_ne_zero (α := ℚ)) (by simpa using congrFun hmem.1 (0 : Fin 2))
  have top_vanish : ∀ {A B : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ))}, IsLagrangian (darbouxForm 2
    ℚ) B → maslovIndex (darbouxForm 2 ℚ) A B ⊤ = 0 := fun {A B} hB => by
      rw [← maslovIndex_cyclic, maslovIndex_eq_demazure hω hB]
      refine sylvesterSig_metabolic (B.comap (A.subtype ∘ₗ LinearMap.snd ℚ B A ∘ₗ (demazureSub B ⊤
        A).subtype)) (fun z hz => hB.isIsotropic hz z.1.1.1 z.1.1.2) (le_trans (fun p hp => ?_)
        le_sup_left)
      suffices horth : p.1.2.1 ∈ (darbouxForm 2 ℚ).orthogonal B by rwa [hB] at horth
      intro b hb
      simpa [polar, demazureQuad] using (hp ⟨(⟨b, hb⟩, 0), Submodule.mem_top⟩ B.zero_mem : polar
        (demazureQuad (darbouxForm 2 ℚ) B ⊤ A) ⟨(⟨b, hb⟩, 0), Submodule.mem_top⟩ p = 0)
  have hqd : matrixQuad S₂ = weightedSumSquares ℚ ![(1 : ℚ), 2] := by
    ext x
    simp only [matrixQuad_apply, weightedSumSquares_apply, dotProduct, mulVec_diagonal, smul_eq_mul,
      S₂]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨graphSubmodule 0, graphSubmodule S₂, verticalFiber 2 ℚ, ⊤,
    (isLagrangian_graphSubmodule_iff _).mpr isSymm_zero, hL₂, hL₃, hnot_iso, ?_⟩
  rw [maslovIndex_graph_vertical (0 : Matrix (Fin 2) (Fin 2) ℚ) S₂, sub_zero, hqd,
    sylvesterSig_sumSquares, Fin.sum_univ_two, top_vanish hL₂, top_vanish hL₃, top_vanish hL₃]
  norm_num
end CoreMaslovTheorems
/-- Skew-Hermitian matrix predicate `Aᴴ = -A` over a ring with involution. -/
def IsSkewHermitian {n : ℕ} {R : Type*} [Star R] [Neg R] (A : Matrix (Fin n) (Fin n) R) : Prop := Aᴴ
    = -A
/-- Hermitian-skew-Hermitian Gram matrix pair over `QuadraticAlgebra F δ 0`. -/
structure UnitaryDualPair (m n : ℕ) (F : Type*) [Zero F] (δ : F) where
  /-- Hermitian Gram matrix on the `m`-dimensional `E_δ`-module `V`. -/
  hermitianGram : Matrix (Fin m) (Fin m) (QuadraticAlgebra F δ 0)
  /-- Skew-Hermitian Gram matrix on the `n`-dimensional `E_δ`-module `W₀`. -/
  skewGram : Matrix (Fin n) (Fin n) (QuadraticAlgebra F δ 0)
/-- Nondegeneracy predicate for a `UnitaryDualPair`. -/
def IsNondegenerateDualPair {m n : ℕ} {F : Type*} [CommRing F] {δ : F} (P : UnitaryDualPair m n F δ)
    : Prop := δ ≠ 0 ∧ P.hermitianGram.IsHermitian ∧ IsUnit P.hermitianGram.det ∧ IsSkewHermitian
    P.skewGram ∧ IsUnit P.skewGram.det
private def reLinear (F : Type*) [CommRing F] (δ : F) : QuadraticAlgebra F δ 0 →ₗ[F] F :=
  { toFun := fun z => z.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
private theorem re_C {F : Type*} [Zero F] {δ : F} (x : F) : (C x : QuadraticAlgebra F δ 0).re = x :=
    rfl
private theorem im_C {F : Type*} [Zero F] {δ : F} (x : F) : (C x : QuadraticAlgebra F δ 0).im = 0 :=
    rfl
private theorem star_smul_qa {F : Type*} [CommRing F] {δ : F} (c : F) (z : QuadraticAlgebra F δ 0) :
    star (c • z) = c • star z := QuadraticAlgebra.ext (by simp) (by simp)
/-- Base rank-one trace-symplectic bilinear form `(u, v) ↦ (star u ⬝ᵥ (S *ᵥ v)).re` on `E_δ^n`. -/
def baseUnitaryForm {n : ℕ} {F : Type*} [CommRing F] {δ : F} (S : Matrix (Fin n) (Fin n)
    (QuadraticAlgebra F δ 0)) : BilinForm F (Fin n → QuadraticAlgebra F δ 0) :=
  LinearMap.mk₂ F (fun u v => (star u ⬝ᵥ (S *ᵥ v)).re) (fun _ _ _ => by rw [star_add,
    add_dotProduct, re_add])
    (fun c u _ => by rw [show star (c • u) = c • star u from funext fun _ => star_smul_qa c _,
      smul_dotProduct, re_smul, smul_eq_mul])
    (fun _ _ _ => by rw [Matrix.mulVec_add, dotProduct_add, re_add])
    (fun _ _ _ => by rw [Matrix.mulVec_smul, dotProduct_smul, re_smul, smul_eq_mul])
/-- Trace-symplectic `F`-bilinear form `(X, Y) ↦ (tr(Xᴴ * H_V * Y * H_Wᵀ)).re`. -/
def traceForm {m n : ℕ} {F : Type*} [CommRing F] {δ : F} (P : UnitaryDualPair m n F δ) : BilinForm F
    (Matrix (Fin m) (Fin n) (QuadraticAlgebra F δ 0)) :=
  LinearMap.mk₂ F (fun X Y => (Matrix.trace (Xᴴ * P.hermitianGram * Y * P.skewGramᵀ)).re) (fun _ _ _
    => by rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
    Matrix.trace_add, re_add])
    (fun c X _ => by rw [show (c • X)ᴴ = c • Xᴴ from Matrix.ext fun _ _ => star_smul_qa c _,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, re_smul, smul_eq_mul])
    (fun _ _ _ => by rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, re_add])
    (fun _ _ _ => by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, re_smul, smul_eq_mul])
/-- Expressing `traceForm` via half the quadratic algebra trace `Tr_{E/F}`. -/
theorem traceForm_eq_half_trace {m n : ℕ} {F : Type*} [Field F] [CharZero F] {δ : F} (P :
    UnitaryDualPair m n F δ) (X Y : Matrix (Fin m) (Fin n) (QuadraticAlgebra F δ 0)) : traceForm P X
    Y = QuadraticAlgebra.trace (Matrix.trace (Xᴴ * P.hermitianGram * Y * P.skewGramᵀ)) / 2 := by
  change (Matrix.trace (Xᴴ * P.hermitianGram * Y * P.skewGramᵀ)).re = _
  rw [QuadraticAlgebra.trace_def, zero_mul, add_zero, mul_div_cancel_left₀ _ two_ne_zero]
private theorem quad_eq_zero {F : Type*} [Field F] {δ : F} (hδ : δ ≠ 0) {z : QuadraticAlgebra F δ 0}
    (h1 : z.re = 0) (hω : (z * (⟨0, 1⟩ : QuadraticAlgebra F δ 0)).re = 0) : z = 0 := by
  simp only [re_mul, mul_zero, mul_one, zero_add] at hω
  exact QuadraticAlgebra.ext h1 ((mul_eq_zero.mp hω).resolve_left hδ)
/-- Any `IsNondegenerateDualPair P` yields a symplectic form of `F`-dimension `2 m n`. -/
theorem isSymplecticForm_traceForm {m n : ℕ} {F : Type*} [Field F] [CharZero F] {δ : F} {P :
    UnitaryDualPair m n F δ} (hP : IsNondegenerateDualPair P) : IsSymplecticForm (traceForm P) ∧
    finrank F (Matrix (Fin m) (Fin n) (QuadraticAlgebra F δ 0)) = 2 * m * n := by
  rcases hP with ⟨hδ, hH, huH, hS, huS⟩
  have hST : (P.skewGramᵀ)ᴴ = -P.skewGramᵀ := Matrix.ext fun i j => by
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrFun (congrFun hS j) i
  have halt : (traceForm P).IsAlt := fun X => by
    change (Matrix.trace (Xᴴ * P.hermitianGram * X * P.skewGramᵀ)).re = 0
    let M := Xᴴ * P.hermitianGram * X * P.skewGramᵀ
    have hconj : star (Matrix.trace M) = -Matrix.trace M := by
      rw [← Matrix.trace_conjTranspose, (show Mᴴ = -(P.skewGramᵀ * (Xᴴ * P.hermitianGram * X)) by
        simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, hST,
          Matrix.mul_assoc, Matrix.neg_mul]), Matrix.trace_neg, Matrix.trace_mul_comm]
    exact CharZero.eq_neg_self_iff.mp (by simpa using congrArg QuadraticAlgebra.re hconj)
  refine ⟨⟨halt, (LinearMap.IsRefl.nondegenerate_iff_separatingLeft halt.isRefl).mpr fun X hX =>
    ?_⟩,
    by simp [finrank_matrix, QuadraticAlgebra.finrank_eq_two, mul_assoc, mul_comm, mul_left_comm]⟩
  let A := P.skewGramᵀ * Xᴴ * P.hermitianGram
  have hA0 : A = 0 := Matrix.ext fun k j => by
    have eval_c : ∀ c : QuadraticAlgebra F δ 0, (A k j * c).re = 0 := fun c => by
      have htr : Matrix.trace (Xᴴ * P.hermitianGram * Matrix.single j k c * P.skewGramᵀ) = A k j * c
        := by
        rw [Matrix.trace_mul_comm, (show P.skewGramᵀ * (Xᴴ * P.hermitianGram * Matrix.single j k c)
          = A * Matrix.single j k c by simp only [A, Matrix.mul_assoc])]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, ite_and]
      exact (congrArg QuadraticAlgebra.re htr).symm.trans (hX (Matrix.single j k c))
    exact quad_eq_zero hδ (by simpa using eval_c 1) (eval_c ⟨0, 1⟩)
  rw [← Matrix.conjTranspose_conjTranspose X, (show Xᴴ = P.skewGramᵀ⁻¹ * A * P.hermitianGram⁻¹ by
    rw [← Matrix.mul_assoc P.skewGramᵀ⁻¹, ← Matrix.mul_assoc P.skewGramᵀ⁻¹, Matrix.nonsing_inv_mul _
      (Matrix.det_transpose P.skewGram ▸ huS), Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ huH, Matrix.mul_one]),
    hA0, Matrix.mul_zero, Matrix.zero_mul, Matrix.conjTranspose_zero]
/-- Unitary Lagrangian predicate `{v | ∀ u ∈ L, star u ⬝ᵥ (S *ᵥ v) = 0} = L` over `E_δ`. -/
def IsUnitaryLagrangian {n : ℕ} {F : Type*} [CommRing F] {δ : F} (S : Matrix (Fin n) (Fin n)
    (QuadraticAlgebra F δ 0)) (L : Submodule (QuadraticAlgebra F δ 0) (Fin n → QuadraticAlgebra F δ
    0)) : Prop := ∀ v, (∀ u ∈ L, star u ⬝ᵥ (S *ᵥ v) = 0) ↔ v ∈ L
/-- Induced `F`-submodule `{X | ∀ i, X i ∈ L}` corresponding to `V ⊗_{E_δ} L`. -/
def inducedLag (m : ℕ) {n : ℕ} {F : Type*} [CommRing F] {δ : F} (L : Submodule (QuadraticAlgebra F δ
    0) (Fin n → QuadraticAlgebra F δ 0)) : Submodule F (Matrix (Fin m) (Fin n) (QuadraticAlgebra F δ
    0)) :=
  { carrier := {X | ∀ i, X i ∈ L}, zero_mem' := fun _ => L.zero_mem,
    add_mem' := fun hX hY i => L.add_mem (hX i) (hY i),
    smul_mem' := fun c X hX i => (smul_one_smul (QuadraticAlgebra F δ 0) c (X i) ▸ L.smul_mem _ (hX
      i) : c • X i ∈ L) }
private theorem tr_rows {m n : ℕ} {F : Type*} [CommRing F] {δ : F} (H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F δ 0)) (S : Matrix (Fin n) (Fin n) (QuadraticAlgebra F δ 0)) (X Y : Matrix
    (Fin m) (Fin n) (QuadraticAlgebra F δ 0)) : Matrix.trace (Xᴴ * H * Y * Sᵀ) = ∑ i, ∑ j, H i j *
    (star (X i) ⬝ᵥ (S *ᵥ Y j)) := by
  rw [(show Xᴴ * H * Y * Sᵀ = Xᴴ * (H * (Y * Sᵀ)) by simp only [Matrix.mul_assoc]),
    Matrix.trace_mul_comm, (show H * (Y * Sᵀ) * Xᴴ = H * (Y * Sᵀ * Xᴴ) by
      simp only [Matrix.mul_assoc])]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (H i j * ·)
    (Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans (congrArg (star (X i k) * ·)
    (Finset.sum_congr rfl fun l _ => mul_comm _ _)))
/-- Every unitary Lagrangian `L` in `(W₀, H_{W₀})` induces an `F`-Lagrangian `V ⊗_{E_δ} L`. -/
theorem isLagrangian_inducedLag {m n : ℕ} {F : Type*} [Field F] {δ : F} {P : UnitaryDualPair m n F
    δ} (hP : IsNondegenerateDualPair P) {L : Submodule (QuadraticAlgebra F δ 0) (Fin n →
    QuadraticAlgebra F δ 0)} (hL : IsUnitaryLagrangian P.skewGram L) : IsLagrangian (traceForm P)
    (inducedLag m L) := Submodule.ext fun Y => by
  rcases hP with ⟨hδ, _, huH, _, _⟩
  simp only [BilinForm.mem_orthogonal_iff]
  refine ⟨fun horth j => (hL (Y j)).mp fun u hu => ?_, fun hY X hX => ?_⟩
  · let v : Fin m → QuadraticAlgebra F δ 0 := fun b => star u ⬝ᵥ (P.skewGram *ᵥ Y b)
    have hHv : P.hermitianGram *ᵥ v = 0 := funext fun a => by
      have eval_c : ∀ c : QuadraticAlgebra F δ 0, ((P.hermitianGram *ᵥ v) a * c).re = 0 := fun c =>
        by
        let X : Matrix (Fin m) (Fin n) (QuadraticAlgebra F δ 0) := Pi.single a (star c • u)
        have hXL : X ∈ inducedLag m L := fun i => if hia : i = a then
            hia ▸ by simpa [X] using L.smul_mem (star c) hu
          else by simp [X, Pi.single_eq_of_ne hia]
        have h0 : (Matrix.trace (Xᴴ * P.hermitianGram * Y * P.skewGramᵀ)).re = 0 := horth X hXL
        rw [tr_rows] at h0
        have hrow : ∀ i, (∑ b, P.hermitianGram i b * (star (X i) ⬝ᵥ (P.skewGram *ᵥ Y b))) = if i = a
          then (P.hermitianGram *ᵥ v) a * c else 0 := fun i =>
          if hia : i = a then by
            subst hia
            have hdt : ∀ b, star (X i) ⬝ᵥ (P.skewGram *ᵥ Y b) = c * v b := fun b => by
              rw [show star (X i) = c • star u from funext fun k => by simp [X, mul_comm],
                smul_dotProduct, smul_eq_mul]
            simp only [ite_true]
            rw [Finset.sum_congr rfl fun b _ => congrArg (P.hermitianGram i b * ·) (hdt b)]
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ => (mul_assoc _ c (v b)).symm.trans (mul_right_comm _
              c (v b))
          else by simp [hia, X]
        simpa [hrow] using h0
      exact quad_eq_zero hδ (by simpa using eval_c 1) (eval_c ⟨0, 1⟩)
    exact congrFun (by
      rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul _ huH, ← Matrix.mulVec_mulVec, hHv,
        Matrix.mulVec_zero] : v = 0) j
  · change (Matrix.trace (Xᴴ * P.hermitianGram * Y * P.skewGramᵀ)).re = 0
    rw [tr_rows]
    simp [show ∀ i j, star (X i) ⬝ᵥ (P.skewGram *ᵥ Y j) = 0 from fun i j => (hL (Y j)).mpr (hY j) (X
      i) (hX i)]
/-- Standard split skew-Hermitian `2r × 2r` Gram matrix `[[0, I_r], [-I_r, 0]]` on `Fin (r + r)`. -/
def splitSkewGram (r : ℕ) (F : Type*) [CommRing F] (δ : F) : Matrix (Fin (r + r)) (Fin (r + r))
    (QuadraticAlgebra F δ 0) := (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) _) 1 (-1)
    0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
/-- `splitSkewGram r F δ` is skew-Hermitian with unit determinant `1`. -/
theorem isSkewHermitian_splitSkewGram (r : ℕ) (F : Type*) [CommRing F] (δ : F) : IsSkewHermitian
    (splitSkewGram r F δ) ∧ IsUnit (splitSkewGram r F δ).det := by
  let J : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (QuadraticAlgebra F δ 0) := Matrix.fromBlocks 0 1
    (-1) 0
  have hneg_sub : (-J).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = -splitSkewGram r F δ :=
    congrFun₂ (Matrix.submatrix_neg J) _ _
  have hJH : Jᴴ = -J := by
    rw [show J = Matrix.fromBlocks 0 1 (-1) 0 from rfl, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
      Matrix.fromBlocks_neg, neg_zero, neg_neg]
  have hJ2 : J * (-J) = 1 := by
    rw [show J = Matrix.fromBlocks 0 1 (-1) 0 from rfl, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  refine ⟨by rw [IsSkewHermitian, ← hneg_sub, ← hJH, splitSkewGram, Matrix.conjTranspose_submatrix],
    ?_⟩
  have hmul : splitSkewGram r F δ * (-splitSkewGram r F δ) = 1 := by
    rw [← hneg_sub, splitSkewGram, Matrix.submatrix_mul_equiv, hJ2, Matrix.submatrix_one_equiv]
  exact isUnit_iff_exists_inv.mpr ⟨(-splitSkewGram r F δ).det,
    by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
/-- Local existence of a skew-Hermitian matrix over `QuadraticAlgebra ℚ (-1) 0`. -/
theorem exists_isSkewHermitian : ∃ A : Matrix (Fin 4) (Fin 4) (QuadraticAlgebra ℚ (-1) 0),
    IsSkewHermitian A := ⟨splitSkewGram 2 ℚ (-1), (isSkewHermitian_splitSkewGram 2 ℚ (-1)).1⟩
/-- Unitary vertical fiber `{u : Fin (r + r) → E_δ | ∀ k, u (castAdd r k) = 0}`. -/
def unitaryVertical (r : ℕ) (F : Type*) [CommRing F] (δ : F) : Submodule (QuadraticAlgebra F δ 0)
    (Fin (r + r) → QuadraticAlgebra F δ 0) :=
  { carrier := {u | ∀ k : Fin r, u (Fin.castAdd r k) = 0}, zero_mem' := fun _ => rfl,
    add_mem' := fun ha hb k => (by simp [ha k, hb k]),
    smul_mem' := fun _ _ hu k => (by simp [hu k]) }
/-- Unitary graph submodule `{u : Fin (r + r) → E_δ | u₂ = T *ᵥ u₁}` of an `r × r` matrix `T`. -/
def unitaryGraph {r : ℕ} {F : Type*} [CommRing F] {δ : F} (T : Matrix (Fin r) (Fin r)
    (QuadraticAlgebra F δ 0)) : Submodule (QuadraticAlgebra F δ 0) (Fin (r + r) → QuadraticAlgebra F
    δ 0) :=
  { carrier := {u | (T *ᵥ fun k => u (Fin.castAdd r k)) = fun k => u (Fin.natAdd r k)},
    zero_mem' := (by simp [show (fun _ : Fin r => (0 : QuadraticAlgebra F δ 0)) = 0 from rfl]),
    add_mem' := fun ha hb => (Matrix.mulVec_add T _ _).trans (congrArg₂ (· + ·) ha hb),
    smul_mem' := fun c _ hu => (Matrix.mulVec_smul T c _).trans (congrArg (c • ·) hu) }
private def pairVec {r : ℕ} {α : Type*} (a b : Fin r → α) : Fin (r + r) → α := Sum.elim a b ∘
    finSumFinEquiv.symm
@[simp] private theorem pairVec_cast {r : ℕ} {α : Type*} (a b : Fin r → α) (k : Fin r) : pairVec a b
    (Fin.castAdd r k) = a k := by simp [pairVec]
private theorem pairVec_nat {r : ℕ} {α : Type*} (a b : Fin r → α) (k : Fin r) : pairVec a b
    (Fin.natAdd r k) = b k := by
  simpa [pairVec] using congrArg (Sum.elim a b) (finSumFinEquiv.symm_apply_apply (Sum.inr k))
private theorem pairVec_ext {r : ℕ} {α : Type*} {a b : Fin r → α} {u : Fin (r + r) → α} (ha : ∀ k, a
    k = u (Fin.castAdd r k)) (hb : ∀ k, b k = u (Fin.natAdd r k)) : pairVec a b = u := funext fun
    idx
    => by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
  cases s with | inl k => exact (pairVec_cast a b k).trans (ha k)
               | inr k => exact (pairVec_nat a b k).trans (hb k)
private theorem skew_sesq {r : ℕ} {F : Type*} [CommRing F] {δ : F} (u v : Fin (r + r) →
    QuadraticAlgebra F δ 0) : star u ⬝ᵥ (splitSkewGram r F δ *ᵥ v) = (star fun k => u (Fin.castAdd r
    k)) ⬝ᵥ (fun k => v (Fin.natAdd
    r k)) - (star fun k => u (Fin.natAdd r k)) ⬝ᵥ (fun k => v (Fin.castAdd r k)) := by
  have hcast : ∀ k : Fin r, finSumFinEquiv.symm (Fin.castAdd r k) = Sum.inl k := fun k =>
    finSumFinEquiv.symm_apply_apply (Sum.inl k)
  have hnat : ∀ k : Fin r, finSumFinEquiv.symm (Fin.natAdd r k) = Sum.inr k := fun k =>
    finSumFinEquiv.symm_apply_apply (Sum.inr k)
  rw [dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.mulVec, dotProduct, ←
    finSumFinEquiv.sum_comp, Fintype.sum_sum_type, splitSkewGram, Matrix.submatrix_apply, hcast,
    hnat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, ite_mul, one_mul, neg_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Pi.star_apply, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
private theorem star_mulVec_dot {n : ℕ} {R : Type*} [CommSemiring R] [StarRing R] {T : Matrix (Fin
    n) (Fin n) R} (hT : T.IsHermitian) (x y : Fin n → R) : star (T *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (T *ᵥ y)
    :=
    by
  rw [Matrix.star_mulVec, hT.eq, Matrix.dotProduct_mulVec]
private theorem star_single_one {r : ℕ} {F : Type*} [CommRing F] {δ : F} (i : Fin r) : star
    (Pi.single i (1 : QuadraticAlgebra F δ 0) : Fin r → QuadraticAlgebra F δ 0) = Pi.single i 1 :=
  funext fun k => if h : k = i then by simp [h] else by simp [h]
/-- `unitaryVertical r F δ` is a unitary Lagrangian in `splitSkewGram r F δ`. -/
theorem isUnitaryLagrangian_vertical (r : ℕ) (F : Type*) [CommRing F] (δ : F) : IsUnitaryLagrangian
    (splitSkewGram r F δ) (unitaryVertical r F δ) := fun v => by
  refine ⟨fun hv k => ?_, fun hv u hu => ?_⟩
  · simpa only [skew_sesq, pairVec_cast, pairVec_nat, star_zero, zero_dotProduct, star_single_one,
      single_dotProduct, one_mul, zero_sub, neg_eq_zero] using hv (pairVec 0 (Pi.single k 1)) (fun j
      => pairVec_cast _ _ j)
  · simp [skew_sesq, show (fun k => u (Fin.castAdd r k)) = 0 from funext hu, show (fun k => v
      (Fin.castAdd r k)) = 0 from funext hv]
/-- Local existence of a unitary Lagrangian submodule over `QuadraticAlgebra ℚ (-1) 0`. -/
theorem exists_isUnitaryLagrangian : ∃ L : Submodule (QuadraticAlgebra ℚ (-1) 0) (Fin 4 →
    QuadraticAlgebra ℚ (-1) 0), IsUnitaryLagrangian (splitSkewGram 2 ℚ (-1)) L := ⟨unitaryVertical 2
    ℚ (-1), isUnitaryLagrangian_vertical 2 ℚ (-1)⟩
/-- `unitaryGraph T` is a unitary Lagrangian in `splitSkewGram r F δ` iff `T.IsHermitian`. -/
theorem isUnitaryLagrangian_graph_iff {r : ℕ} {F : Type*} [CommRing F] {δ : F} (T : Matrix (Fin r)
    (Fin r) (QuadraticAlgebra F δ 0)) : IsUnitaryLagrangian (splitSkewGram r F δ) (unitaryGraph T) ↔
    T.IsHermitian := by
  let e1 : Fin r → Fin r → QuadraticAlgebra F δ 0 := fun i => Pi.single i 1
  have hmem : ∀ x : Fin r → QuadraticAlgebra F δ 0, pairVec x (T *ᵥ x) ∈ unitaryGraph T := fun x =>
    by
      change (T *ᵥ fun k => _) = fun k => _
      simp only [pairVec_cast, pairVec_nat]
  refine ⟨fun hL => Matrix.ext fun i j => ?_, fun hT v => ⟨fun hv => funext fun i => ?_, fun hv u hu
    => ?_⟩⟩
  · have hv := (hL _).mpr (hmem (e1 i)) (pairVec (e1 j) (T *ᵥ e1 j)) (hmem (e1 j))
    simp only [skew_sesq, pairVec_cast, pairVec_nat, e1, star_single_one, single_dotProduct,
      one_mul, dotProduct_single, mul_one, Matrix.mulVec_single_one, Matrix.col_apply,
      Pi.star_apply, sub_eq_zero] at hv
    simpa [Matrix.conjTranspose_apply] using congrArg star hv
  · have h0 := hv (pairVec (e1 i) (T *ᵥ e1 i)) (hmem (e1 i))
    simp only [skew_sesq, pairVec_cast, pairVec_nat, e1, star_single_one, single_dotProduct,
      one_mul, Matrix.mulVec_single_one, sub_eq_zero] at h0
    rw [h0]
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.col_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * v (Fin.castAdd r k)) (hT.apply i k).symm
  · rw [skew_sesq, show (fun k => u (Fin.natAdd r k)) = _ from hu.symm, show (fun k => v (Fin.natAdd
      r k)) = _ from hv.symm, star_mulVec_dot hT, sub_self]
/-- Real-part Hermitian trace quadratic form `v ↦ (star v ⬝ᵥ (H *ᵥ v)).re` on `E_δ^m`. -/
def hermitianQuad {m : ℕ} {F : Type*} [CommRing F] {δ : F} (H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F δ 0)) : QuadraticForm F (Fin m → QuadraticAlgebra F δ 0) :=
    LinearMap.BilinMap.toQuadraticMap (baseUnitaryForm H)
/-- Hermitian inertia signature `sylvesterSig (hermitianQuad H) / 2 : ℤ`. -/
noncomputable def hermitianSig {m : ℕ} {F : Type*} [CommRing F] [LinearOrder F] {δ : F} (H : Matrix
    (Fin m) (Fin m) (QuadraticAlgebra F δ 0)) : ℤ := sylvesterSig (hermitianQuad H) / 2
/-- Exact Sylvester signature of `hermitianQuad` on a real diagonal matrix over `E_{-κ}`. -/
theorem sylvesterSig_hermDiag {m : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {κ : F} (hκ : 0 < κ) (d : Fin m → F) : sylvesterSig (hermitianQuad (Matrix.diagonal (C ∘ d) :
    Matrix (Fin m) (Fin m) (QuadraticAlgebra F (-κ) 0))) = 2 * ∑ i : Fin m, (if 0 < d i then (1 : ℤ)
    else if d i < 0 then -1 else 0) := by
  have eqv : QuadraticMap.Equivalent (hermitianQuad (Matrix.diagonal (C ∘ d) : Matrix (Fin m) (Fin
    m) (QuadraticAlgebra F (-κ) 0))) (weightedSumSquares F (Sum.elim d (fun i => d i * κ))) :=
    ⟨{ toFun := fun u => Sum.elim (fun i => (u i).re) (fun i => (u i).im),
       invFun := fun f i => ⟨f (Sum.inl i), f (Sum.inr i)⟩,
       left_inv := fun _ => funext fun _ => QuadraticAlgebra.ext rfl rfl,
       right_inv := fun f => funext fun s => Sum.casesOn s (fun _ => rfl) (fun _ => rfl),
       map_add' := fun _ _ => funext fun s => Sum.casesOn s (fun _ => rfl) (fun _ => rfl),
       map_smul' := fun _ _ => funext fun s => Sum.casesOn s (fun _ => rfl) (fun _ => rfl),
       map_app' := fun u => by
         simp only [weightedSumSquares_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
           smul_eq_mul, hermitianQuad, baseUnitaryForm, LinearMap.BilinMap.toQuadraticMap_apply,
           LinearMap.mk₂_apply, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply,
           Function.comp_apply]
         have hre_sum : (∑ x, star (u x) * (C (d x) * u x)).re = ∑ x, (star (u x) * (C (d x) * u
           x)).re := map_sum (reLinear F (-κ)) _ _
         rw [hre_sum, ← Finset.sum_add_distrib]
         refine Finset.sum_congr rfl fun i _ => ?_
         simp only [re_mul, im_mul, re_star, im_star, re_C, im_C]
         ring }⟩
  rw [sylvesterSig_of_equiv eqv, sylvesterSig_sumSquares, Fintype.sum_sum_type]
  have hinl : (∑ i : Fin m, if 0 < Sum.elim d (fun j => d j * κ) (Sum.inl i) then (1 : ℤ) else if
    Sum.elim d (fun j => d j * κ) (Sum.inl i) < 0 then -1 else 0) = ∑ i : Fin m, if 0 < d i then (1
    : ℤ) else if d i < 0 then -1 else 0 := rfl
  have hinr : (∑ i : Fin m, if 0 < Sum.elim d (fun j => d j * κ) (Sum.inr i) then (1 : ℤ) else if
    Sum.elim d (fun j => d j * κ) (Sum.inr i) < 0 then -1 else 0) = ∑ i : Fin m, if 0 < d i then (1
    : ℤ) else if d i < 0 then -1 else 0 := Finset.sum_congr rfl fun i _ => by
      simp [mul_pos_iff_of_pos_right hκ, mul_neg_iff, hκ, not_lt.mpr hκ.le]
  rw [hinl, hinr, ← two_mul]
private noncomputable def quadCongr {m : ℕ} {F : Type*} [CommRing F] {δ : F} {H Q : Matrix (Fin m)
    (Fin m) (QuadraticAlgebra F δ 0)} (hQu : IsUnit Q.det) : QuadraticMap.IsometryEquiv
    (hermitianQuad (Qᴴ * H * Q)) (hermitianQuad H) :=
  { toFun := fun u => Q *ᵥ u, invFun := fun v => Q⁻¹ *ᵥ v,
    left_inv := fun u => (Matrix.mulVec_mulVec u Q⁻¹ Q).trans (by simp [Matrix.nonsing_inv_mul _
      hQu] : (Q⁻¹ * Q) *ᵥ u = u),
    right_inv := fun v => (Matrix.mulVec_mulVec v Q Q⁻¹).trans (by simp [Matrix.mul_nonsing_inv _
      hQu] : (Q * Q⁻¹) *ᵥ v = v),
    map_add' := Matrix.mulVec_add Q,
    map_smul' := fun c u => (congrArg (Q *ᵥ ·) (smul_one_smul (QuadraticAlgebra F δ 0) c
    u).symm).trans ((Matrix.mulVec_smul Q _ u).trans (smul_one_smul _ c _)),
    map_app' := fun u => by
      change (star (Q *ᵥ u) ⬝ᵥ (H *ᵥ (Q *ᵥ u))).re = (star u ⬝ᵥ ((Qᴴ * H * Q) *ᵥ u)).re
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
        ← Matrix.dotProduct_mulVec] }
/-- Unitary congruence invariance of `hermitianSig` and induced unitary Maslov indices. -/
theorem unitary_maslovIndex_congr {m n : ℕ} {F : Type*} [Field F] [LinearOrder F] {δ : F} (P :
    UnitaryDualPair m n F δ) {Q : Matrix (Fin m) (Fin m) (QuadraticAlgebra F δ 0)} (hQu : IsUnit
    Q.det) (L₁ L₂ L₃ : Submodule (QuadraticAlgebra F δ 0) (Fin n → QuadraticAlgebra F δ 0)) :
    hermitianSig (Qᴴ * P.hermitianGram * Q) = hermitianSig P.hermitianGram ∧ maslovIndex (traceForm
    ⟨Qᴴ * P.hermitianGram * Q, P.skewGram⟩) (inducedLag m L₁) (inducedLag m L₂) (inducedLag m L₃) =
    maslovIndex (traceForm P) (inducedLag m L₁) (inducedLag m L₂) (inducedLag m L₃) := by
  refine ⟨congrArg (· / 2) (sylvesterSig_of_equiv ⟨quadCongr hQu⟩), ?_⟩
  let Φ : Matrix (Fin m) (Fin n) (QuadraticAlgebra F δ 0) ≃ₗ[F] Matrix (Fin m) (Fin n)
      (QuadraticAlgebra F δ 0) :=
    { toFun := fun U => Q * U, invFun := fun X => Q⁻¹ * X,
      left_inv := fun U => (by simp [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQu]),
      right_inv := fun X => (by simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQu]),
      map_add' := Matrix.mul_add Q, map_smul' := fun c U => Matrix.mul_smul Q c U }
  have hΦ_form : ∀ U V, traceForm P (Φ U) (Φ V) = traceForm ⟨Qᴴ * P.hermitianGram * Q, P.skewGram⟩ U
    V := fun U V => by
    simp only [Φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, traceForm,
      LinearMap.mk₂_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have mul_mem : ∀ (M : Matrix (Fin m) (Fin m) (QuadraticAlgebra F δ 0)) (U : Matrix (Fin m) (Fin n)
      (QuadraticAlgebra F δ 0)) (L : Submodule (QuadraticAlgebra F δ 0) (Fin n → QuadraticAlgebra F
      δ 0)), U ∈ inducedLag m L → M * U ∈ inducedLag m L := fun M U L hU i => by
    change (M * U) i ∈ L
    rw [show (M * U) i = ∑ a, M i a • U a from funext fun _ => by simp [Matrix.mul_apply]]
    exact Submodule.sum_mem L fun a _ => L.smul_mem (M i a) (hU a)
  have hΦ_ind : ∀ L : Submodule (QuadraticAlgebra F δ 0) (Fin n → QuadraticAlgebra F δ 0),
      (inducedLag m L).map Φ.toLinearMap = inducedLag m L := fun L => Submodule.ext fun X =>
      ⟨fun ⟨U, hU, hUX⟩ => hUX ▸ mul_mem Q U L hU, fun hX => ⟨Q⁻¹ * X, mul_mem Q⁻¹ X L hX,
        Φ.apply_symm_apply X⟩⟩
  rw [← maslovIndex_map Φ hΦ_form, hΦ_ind, hΦ_ind, hΦ_ind]
private theorem maslovIndex_smul {F W : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (c : F) (ω : BilinForm F W) (L₁ L₂ L₃ :
    Submodule F W) : maslovIndex (c • ω) L₁ L₂ L₃ = (if 0 < c then 1 else if c < 0 then -1 else 0) *
    maslovIndex ω L₁ L₂ L₃ := by
  have hk : kashiwaraQuad (c • ω) L₁ L₂ L₃ = c • kashiwaraQuad ω L₁ L₂ L₃ :=
    QuadraticMap.ext fun _ => by simp [kashiwaraQuad_apply, mul_add]
  rw [maslovIndex, hk]
  if hp : 0 < c then simp [sylvesterSig_smul_pos hp, hp, maslovIndex]
  else if hn : c < 0 then
    have hneg : c • kashiwaraQuad ω L₁ L₂ L₃ = (-c) • -kashiwaraQuad ω L₁ L₂ L₃ :=
      QuadraticMap.ext fun _ => by simp
    rw [hneg, sylvesterSig_smul_pos (neg_pos.mpr hn), sylvesterSig_neg]
    simp [hp, hn, maslovIndex]
  else
    rw [le_antisymm (not_lt.mp hp) (not_lt.mp hn), zero_smul, sylvesterSig_metabolic ⊤ (fun _ _ =>
      rfl) (le_top.trans le_sup_left)]
    simp
private theorem umaslov_diag {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {δ : F}
    {n : ℕ} (S : Matrix (Fin n) (Fin n) (QuadraticAlgebra F δ 0)) (L₁ L₂ L₃ : Submodule
    (QuadraticAlgebra F δ 0) (Fin n → QuadraticAlgebra F δ 0)) : ∀ {m : ℕ} (d : Fin m → F),
    maslovIndex (traceForm ⟨Matrix.diagonal (C ∘ d), S⟩) (inducedLag m L₁) (inducedLag m L₂)
    (inducedLag m L₃) = (∑ i : Fin m, if 0 < d i then (1 : ℤ) else if d i < 0 then -1 else 0) *
    maslovIndex (baseUnitaryForm S) (L₁.restrictScalars F) (L₂.restrictScalars F)
    (L₃.restrictScalars F)
  | 0, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul]
      exact sylvesterSig_metabolic ⊤ (fun z _ => by rw [Subsingleton.elim z 0, map_zero])
        (le_top.trans le_sup_left)
  | m + 1, d => by
      let ωm := traceForm (⟨Matrix.diagonal (C ∘ (d ∘ Fin.succ)), S⟩ : UnitaryDualPair m n F δ)
      let splitE : ((Fin n → QuadraticAlgebra F δ 0) × Matrix (Fin m) (Fin n) (QuadraticAlgebra F δ
        0)) ≃ₗ[F] Matrix (Fin (m + 1)) (Fin n) (QuadraticAlgebra F δ 0) :=
        { toFun := fun p => Fin.cons p.1 p.2, invFun := fun X => (X 0, Fin.tail X),
          left_inv := fun _ => Prod.ext rfl (funext fun _ => rfl), right_inv := Fin.cons_self_tail,
          map_add' := fun _ _ => funext fun r => Fin.cases rfl (fun _ => rfl) r,
          map_smul' := fun _ _ => funext fun r => Fin.cases rfl (fun _ => rfl) r }
      have hform : ∀ u v, traceForm ⟨Matrix.diagonal (C ∘ d), S⟩ (splitE u) (splitE v) =
        directSumForm (d 0 • baseUnitaryForm S) ωm u v := fun u v => by
        have h0s : ∀ x : Fin m, ¬ ((0 : Fin (m + 1)) = x.succ) := fun x h => Fin.succ_ne_zero x
          h.symm
        simp only [traceForm, directSumForm, baseUnitaryForm, ωm, LinearMap.mk₂_apply,
          LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          LinearMap.smul_apply, smul_eq_mul, tr_rows, Fin.sum_univ_succ, Matrix.diagonal_apply,
          Fin.succ_ne_zero, h0s, ite_false, ite_true, zero_mul, add_zero, zero_add,
          Finset.sum_const_zero, re_add, Fin.succ_inj, Function.comp_apply, show splitE u 0 = u.1
          from rfl, show splitE v 0 = v.1 from rfl, show ∀ x : Fin m, splitE u x.succ = u.2 x from
          fun _ => rfl, show ∀ x : Fin m, splitE v x.succ = v.2 x from fun _ => rfl]
        congr 1
        simp only [re_mul, re_C, im_C]
        ring
      have hmap : ∀ L : Submodule (QuadraticAlgebra F δ 0) (Fin n → QuadraticAlgebra F δ 0),
        ((L.restrictScalars F).prod (inducedLag m L)).map splitE.toLinearMap = inducedLag (m + 1) L
        := fun L => Submodule.ext fun X => ⟨fun ⟨p, ⟨hp1, hpm⟩, hpX⟩ => hpX ▸ fun i => Fin.cases hp1
        hpm i, fun hX => ⟨(X 0, Fin.tail X), ⟨hX 0, fun i => hX i.succ⟩, Fin.cons_self_tail X⟩⟩
      rw [← hmap L₁, ← hmap L₂, ← hmap L₃, maslovIndex_map splitE hform, maslovIndex_directSum,
        umaslov_diag S L₁ L₂ L₃ (d ∘ Fin.succ), Fin.sum_univ_succ, add_mul, maslovIndex_smul (d 0)
        (baseUnitaryForm S)]
      rfl
/-- Perrin's unitary reduction theorem (Theorem 3.4) factoring through `hermitianSig`. -/
theorem unitary_maslovIndex_eq_mul {m n : ℕ} {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {κ : F} (hκ : 0 < κ) (P : UnitaryDualPair m n F (-κ)) {Q : Matrix (Fin
    m) (Fin m) (QuadraticAlgebra F (-κ) 0)} (hQu : IsUnit Q.det) {d : Fin m → F} (hQd : Qᴴ *
    P.hermitianGram * Q = Matrix.diagonal (C ∘ d)) (L₁ L₂ L₃ : Submodule (QuadraticAlgebra F (-κ) 0)
    (Fin n → QuadraticAlgebra F (-κ) 0)) : maslovIndex (traceForm P) (inducedLag m L₁) (inducedLag m
    L₂) (inducedLag m L₃) = hermitianSig P.hermitianGram * maslovIndex (baseUnitaryForm P.skewGram)
    (L₁.restrictScalars F) (L₂.restrictScalars F) (L₃.restrictScalars F) := by
  obtain ⟨hsig, hmas⟩ := unitary_maslovIndex_congr P hQu L₁ L₂ L₃
  rw [← hmas, ← hsig, hQd, umaslov_diag, hermitianSig, sylvesterSig_hermDiag hκ d,
    Int.mul_ediv_cancel_left _ (by norm_num)]
private theorem isSymplectic_base {n : ℕ} {F : Type*} [Field F] [CharZero F] {δ : F} (hδ : δ ≠ 0) {S
    : Matrix (Fin n) (Fin n) (QuadraticAlgebra F δ 0)} (hS : IsSkewHermitian S) (huS : IsUnit S.det)
    :
    IsSymplecticForm (baseUnitaryForm S) := by
  have halt : (baseUnitaryForm S).IsAlt := fun u => by
    change (star u ⬝ᵥ (S *ᵥ u)).re = 0
    have hst : star (star u ⬝ᵥ (S *ᵥ u)) = -(star u ⬝ᵥ (S *ᵥ u)) := by
      calc star (star u ⬝ᵥ (S *ᵥ u)) = star (S *ᵥ u) ⬝ᵥ u := by
            rw [Matrix.star_dotProduct, star_star]
        _ = -(star u ⬝ᵥ (S *ᵥ u)) := by
          rw [Matrix.star_mulVec, hS, Matrix.vecMul_neg, neg_dotProduct, Matrix.dotProduct_mulVec]
    exact CharZero.eq_neg_self_iff.mp (by simpa [re_star] using congrArg QuadraticAlgebra.re hst)
  refine ⟨halt, (LinearMap.IsRefl.nondegenerate_iff_separatingLeft halt.isRefl).mpr fun u hu =>
    funext fun i => ?_⟩
  have eval_c : ∀ c : QuadraticAlgebra F δ 0, (u i * c).re = 0 := fun c => by
    have hv := hu (S⁻¹ *ᵥ Pi.single i (star c))
    simp only [baseUnitaryForm, LinearMap.mk₂_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      huS, Matrix.one_mulVec, dotProduct_single, Pi.star_apply] at hv
    rw [← star_mul c (u i), mul_comm] at hv
    simpa [re_star] using hv
  exact quad_eq_zero hδ (by simpa using eval_c 1) (eval_c ⟨0, 1⟩)
private theorem isLag_restrict {n : ℕ} {F : Type*} [Field F] {δ : F} (hδ : δ ≠ 0) {S : Matrix (Fin
    n) (Fin n) (QuadraticAlgebra F δ 0)} {L : Submodule (QuadraticAlgebra F δ 0) (Fin n →
    QuadraticAlgebra F δ 0)} (hL : IsUnitaryLagrangian S L) :
    IsLagrangian (baseUnitaryForm S) (L.restrictScalars F) := Submodule.ext fun v => by
  simp only [BilinForm.mem_orthogonal_iff, Submodule.restrictScalars_mem, baseUnitaryForm,
    LinearMap.mk₂_apply]
  refine ⟨fun hv => (hL v).mp fun u hu => quad_eq_zero hδ (hv u hu) ?_,
    fun hv u hu => by rw [(hL v).mpr hv u hu, QuadraticAlgebra.re_zero]⟩
  have h := hv ((⟨0, -1⟩ : QuadraticAlgebra F δ 0) • u) (L.smul_mem _ hu)
  have hst : star ((⟨0, -1⟩ : QuadraticAlgebra F δ 0) • u) = (⟨0, 1⟩ : QuadraticAlgebra F δ 0) •
      star u := funext fun k => by
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, mul_comm (star (u k))]
    exact congrArg (· * star (u k)) (QuadraticAlgebra.ext (by simp) (by simp) : star (⟨0, -1⟩ :
      QuadraticAlgebra F δ 0) = ⟨0, 1⟩)
  rwa [hst, smul_dotProduct, smul_eq_mul, mul_comm] at h
/-- Base unitary graph-vertical Maslov formula on `baseUnitaryForm (splitSkewGram r F (-κ))`. -/
theorem baseUnitaryForm_maslovIndex {r : ℕ} {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {κ : F} (hκ : 0 < κ) {T₁ T₂ : Matrix (Fin r) (Fin r) (QuadraticAlgebra F
    (-κ) 0)} (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) {QT : Matrix (Fin r) (Fin r)
    (QuadraticAlgebra F (-κ) 0)} (hQTu : IsUnit QT.det) {dT : Fin r → F} (hQTd : QTᴴ * (T₂ - T₁) *
    QT = Matrix.diagonal (C ∘ dT)) : maslovIndex (baseUnitaryForm (splitSkewGram r F (-κ)))
    ((unitaryGraph T₁).restrictScalars F) ((unitaryGraph T₂).restrictScalars F) ((unitaryVertical r
    F (-κ)).restrictScalars F) = 2 * hermitianSig (T₂ - T₁) := by
  have hδ : -κ ≠ 0 := neg_ne_zero.mpr hκ.ne'
  have hSk := isSkewHermitian_splitSkewGram r F (-κ)
  rw [maslovIndex_cyclic _ ((unitaryVertical r F (-κ)).restrictScalars F), maslovIndex_eq_demazure
    (isSymplectic_base hδ hSk.1 hSk.2) (isLag_restrict hδ (isUnitaryLagrangian_vertical r F (-κ)))]
  have p_add : ∀ a₁ a₂ b₁ b₂ : Fin r → QuadraticAlgebra F (-κ) 0, pairVec (a₁ + a₂) (b₁ + b₂) =
      pairVec a₁ b₁ + pairVec a₂ b₂ := fun a₁ a₂ b₁ b₂ => funext fun idx => Sum.casesOn
      (motive := fun s => Sum.elim (a₁ + a₂) (b₁ + b₂) s = Sum.elim a₁ b₁ s + Sum.elim a₂ b₂ s)
      (finSumFinEquiv.symm idx) (fun _ => rfl) (fun _ => rfl)
  have p0_add : ∀ b₁ b₂ : Fin r → QuadraticAlgebra F (-κ) 0, pairVec 0 (b₁ + b₂) = pairVec 0 b₁ +
      pairVec 0 b₂ := fun b₁ b₂ => (congrArg (pairVec · (b₁ + b₂)) (add_zero 0).symm).trans
      (p_add 0 0 b₁ b₂)
  have p_smul : ∀ (c : F) (a b : Fin r → QuadraticAlgebra F (-κ) 0), pairVec (c • a) (c • b) = c •
      pairVec a b := fun c a b => funext fun idx => Sum.casesOn (motive := fun s => Sum.elim
      (c • a) (c • b) s = c • Sum.elim a b s) (finSumFinEquiv.symm idx) (fun _ => rfl) fun _ => rfl
  have p0_smul : ∀ (c : F) (b : Fin r → QuadraticAlgebra F (-κ) 0), pairVec 0 (c • b) = c • pairVec
      0 b := fun c b => (congrArg (pairVec · (c • b)) (smul_zero c).symm).trans (p_smul c 0 b)
  have mv_smul : ∀ (M : Matrix (Fin r) (Fin r) (QuadraticAlgebra F (-κ) 0)) (c : F) (x), M *ᵥ (c •
      x) = c • (M *ᵥ x) := fun M c x => by
    rw [← smul_one_smul (QuadraticAlgebra F (-κ) 0) c x, Matrix.mulVec_smul, smul_one_smul]
  have eqv : QuadraticMap.Equivalent (hermitianQuad (T₂ - T₁)) (demazureQuad (baseUnitaryForm
    (splitSkewGram r F (-κ))) ((unitaryVertical r F (-κ)).restrictScalars F) ((unitaryGraph
    T₁).restrictScalars F) ((unitaryGraph T₂).restrictScalars F)) :=
    ⟨{ toFun := fun x => ⟨(⟨pairVec 0 ((T₁ - T₂) *ᵥ x), fun k => pairVec_cast _ _ k⟩, ⟨pairVec x (T₂
         *ᵥ x), (congrArg (T₂ *ᵥ ·) (funext (pairVec_cast x _))).trans (funext
           (pairVec_nat x _)).symm⟩), by
         change (T₁ *ᵥ fun k => pairVec 0 ((T₁ - T₂) *ᵥ x) _ + pairVec x (T₂ *ᵥ x) _) = fun k =>
           pairVec 0 ((T₁ - T₂) *ᵥ x) _ + pairVec x (T₂ *ᵥ x) _
         simp only [pairVec_cast, pairVec_nat, Pi.zero_apply, zero_add]
         exact funext fun k => by simp [Matrix.sub_mulVec]⟩,
       invFun := fun q k => q.1.2.1 (Fin.castAdd r k),
       left_inv := fun _ => funext fun k => pairVec_cast _ _ k,
       right_inv := fun q => by
         let x : Fin r → QuadraticAlgebra F (-κ) 0 := fun k => q.1.2.1 (Fin.castAdd r k)
         have hv : ∀ k, q.1.1.1 (Fin.castAdd r k) = 0 := q.1.1.2
         have hg2 : T₂ *ᵥ x = fun k => q.1.2.1 (Fin.natAdd r k) := q.1.2.2
         have hg1 : (T₁ *ᵥ fun k => q.1.1.1 (Fin.castAdd r k) + x k) = fun k => q.1.1.1 (Fin.natAdd
           r k) + q.1.2.1 (Fin.natAdd r k) := q.2
         have hv2 : (T₁ - T₂) *ᵥ x = fun k => q.1.1.1 (Fin.natAdd r k) := by
           simp only [hv, zero_add] at hg1
           rw [Matrix.sub_mulVec, hg1, hg2]
           exact funext fun _ => add_sub_cancel_right _ _
         exact Subtype.ext (Prod.ext (Subtype.ext (pairVec_ext (fun k => (hv k).symm) (congrFun
           hv2))) (Subtype.ext (pairVec_ext (fun _ => rfl) (congrFun hg2)))),
       map_add' := fun x y => Subtype.ext (Prod.ext (Subtype.ext ((congrArg (pairVec 0)
         (Matrix.mulVec_add _ x y)).trans (p0_add _ _))) (Subtype.ext ((congrArg (pairVec (x + y))
         (Matrix.mulVec_add _ x y)).trans (p_add _ _ _ _)))),
       map_smul' := fun c x => Subtype.ext (Prod.ext (Subtype.ext ((congrArg (pairVec 0) (mv_smul _
         c x)).trans (p0_smul c _))) (Subtype.ext ((congrArg (pairVec (c • x)) (mv_smul _ c
         x)).trans (p_smul c _ _)))),
       map_app' := fun x => by
         change (star (pairVec 0 ((T₁ - T₂) *ᵥ x)) ⬝ᵥ (splitSkewGram r F (-κ) *ᵥ pairVec x (T₂ *ᵥ
           x))).re = (star x ⬝ᵥ ((T₂ - T₁) *ᵥ x)).re
         simp only [skew_sesq, pairVec_cast, pairVec_nat, Pi.zero_apply, show (fun _ : Fin r => (0 :
           QuadraticAlgebra F (-κ) 0)) = 0 from rfl, star_zero, zero_dotProduct, zero_sub, (show T₁
           - T₂ = -(T₂ - T₁) by abel),
           Matrix.neg_mulVec, star_neg, neg_dotProduct, neg_neg, star_mulVec_dot (hT₂.sub hT₁)] }⟩
  have hsigD := sylvesterSig_of_equiv ⟨quadCongr (H := T₂ - T₁) hQTu⟩
  rw [hQTd, sylvesterSig_hermDiag hκ dT] at hsigD
  rw [← sylvesterSig_of_equiv eqv, hermitianSig, ← hsigD, Int.mul_ediv_cancel_left _ (by norm_num)]
/-- Induced unitary graph-vertical Maslov formula `2 * hermitianSig H * hermitianSig (T₂ - T₁)`. -/
theorem unitary_maslovIndex_graph {m r : ℕ} {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {κ : F} (hκ : 0 < κ) {H Q : Matrix (Fin m) (Fin m) (QuadraticAlgebra F
    (-κ) 0)} (hQu : IsUnit Q.det) {d : Fin m → F} (hQd : Qᴴ * H * Q = Matrix.diagonal (C ∘ d)) {T₁
    T₂ : Matrix (Fin r) (Fin r) (QuadraticAlgebra F (-κ) 0)} (hT₁ : T₁.IsHermitian) (hT₂ :
    T₂.IsHermitian) {QT : Matrix (Fin r) (Fin r) (QuadraticAlgebra F (-κ) 0)} (hQTu : IsUnit QT.det)
    {dT : Fin r → F} (hQTd : QTᴴ * (T₂ - T₁) * QT = Matrix.diagonal (C ∘ dT)) : maslovIndex
    (traceForm ⟨H, splitSkewGram r F (-κ)⟩) (inducedLag m (unitaryGraph T₁)) (inducedLag m
    (unitaryGraph T₂)) (inducedLag m (unitaryVertical r F (-κ))) = 2 * hermitianSig H * hermitianSig
    (T₂ - T₁) := by
  rw [unitary_maslovIndex_eq_mul hκ ⟨H, splitSkewGram r F (-κ)⟩ hQu hQd, baseUnitaryForm_maslovIndex
    hκ hT₁ hT₂ hQTu hQTd, ← mul_assoc, mul_comm (hermitianSig H) 2]
/-- Block-diagonal orthogonal sum of two square matrices on `Fin (m₁ + m₂)`. -/
def hermitianSum {m₁ m₂ : ℕ} {R : Type*} [Zero R] (H₁ : Matrix (Fin m₁) (Fin m₁) R) (H₂ : Matrix
    (Fin m₂) (Fin m₂) R) : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) R := (Matrix.fromBlocks H₁ 0 0
    H₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
/-- Standard split hyperbolic Hermitian plane `diag(1, -1)` over `QuadraticAlgebra F δ 0`. -/
def hyperbolicPlane (F : Type*) [CommRing F] (δ : F) : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra F δ
    0) := Matrix.diagonal (C ∘ ![(1 : F), -1])
/-- Witt-class invariance under orthogonal sum with `hyperbolicPlane`. -/
theorem unitary_maslovIndex_hyperbolic {m n : ℕ} {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {κ : F} (hκ : 0 < κ) (d : Fin m → F) (S : Matrix (Fin n) (Fin n)
    (QuadraticAlgebra F (-κ) 0)) (L₁ L₂ L₃ : Submodule (QuadraticAlgebra F (-κ) 0) (Fin n →
    QuadraticAlgebra F (-κ) 0)) : hermitianSig (hermitianSum (Matrix.diagonal (C ∘ d) : Matrix (Fin
    m) (Fin m) (QuadraticAlgebra F (-κ) 0)) (hyperbolicPlane F (-κ))) = hermitianSig
    (Matrix.diagonal (C ∘ d) : Matrix (Fin m) (Fin m) (QuadraticAlgebra F (-κ) 0)) ∧ maslovIndex
    (traceForm ⟨hermitianSum (Matrix.diagonal (C ∘ d)) (hyperbolicPlane F (-κ)), S⟩) (inducedLag (m
    + 2) L₁) (inducedLag (m + 2) L₂) (inducedLag (m + 2) L₃) = maslovIndex (traceForm
    ⟨Matrix.diagonal (C ∘ d), S⟩) (inducedLag m L₁) (inducedLag m L₂) (inducedLag m L₃) := by
  let d' : Fin (m + 2) → F := Sum.elim d ![(1 : F), -1] ∘ finSumFinEquiv.symm
  have hd_eq : hermitianSum (Matrix.diagonal (C ∘ d) : Matrix (Fin m) (Fin m) (QuadraticAlgebra F
      (-κ) 0)) (hyperbolicPlane F (-κ)) = Matrix.diagonal (C ∘ d') := by
    rw [hermitianSum, hyperbolicPlane, Matrix.fromBlocks_diagonal, Matrix.submatrix_diagonal_equiv]
    refine congrArg Matrix.diagonal (funext fun x => ?_)
    dsimp only [Function.comp_apply, d']
    cases finSumFinEquiv.symm x with | inl _ => rfl | inr _ => rfl
  have hsum : (∑ x : Fin (m + 2), if 0 < d' x then (1 : ℤ) else if d' x < 0 then -1 else 0) = ∑ i :
    Fin m, if 0 < d i then (1 : ℤ) else if d i < 0 then -1 else 0 := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [d', Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_lt_one, ite_true, show ¬ ((0
      : F) < -1) from not_lt.mpr (by linarith), (show (-1 : F) < 0 by linarith), ite_false,
      add_neg_cancel, add_zero]
  exact ⟨by rw [hd_eq, hermitianSig, hermitianSig, sylvesterSig_hermDiag hκ,
    sylvesterSig_hermDiag hκ, hsum], by rw [hd_eq, umaslov_diag, umaslov_diag, hsum]⟩
/-- Ground producer 1: positive-definite `U(2)` dual pair (`m = 2, r = 2`) over `ℚ`. -/
def definiteDualPair : UnitaryDualPair 2 4 ℚ (-1) := ⟨Matrix.diagonal (C ∘ ![(2 : ℚ), 3]),
    splitSkewGram 2 ℚ (-1)⟩
/-- Ground producer 2: Witt-trivial split `U(1, 1)` dual pair (`m = 2, r = 3`) over `ℚ`. -/
def splitDualPair : UnitaryDualPair 2 6 ℚ (-1) := ⟨Matrix.diagonal (C ∘ ![(1 : ℚ), -1]),
    splitSkewGram 3 ℚ (-1)⟩
/-- Ground producer 3: indefinite `U(2, 1)` dual pair (`m = 3, r = 2`, negated skew Gram). -/
def indefiniteDualPair : UnitaryDualPair 3 4 ℚ (-1) := ⟨Matrix.diagonal (C ∘ ![(1 : ℚ), 2, -1]),
    -splitSkewGram 2 ℚ (-1)⟩
private theorem herm_rdiag {m : ℕ} (d : Fin m → ℚ) : (Matrix.diagonal (C ∘ d) : Matrix (Fin m) (Fin
    m) (QuadraticAlgebra ℚ (-1) 0)).IsHermitian :=
  Matrix.ext fun i j => if hij : i = j then by
      subst hij
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Function.comp_apply]
      exact QuadraticAlgebra.ext (by simp) (by simp)
    else by simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
private theorem rat_nondeg {m n : ℕ} {P : UnitaryDualPair m n ℚ (-1)} {d : Fin m → ℚ} (hH :
    P.hermitianGram = Matrix.diagonal (C ∘ d)) (hd : ∀ i, d i ≠ 0) (hS : IsSkewHermitian P.skewGram
    ∧ IsUnit P.skewGram.det) : IsNondegenerateDualPair P := by
  refine ⟨by norm_num, hH ▸ herm_rdiag d, hH ▸ ?_, hS.1, hS.2⟩
  rw [Matrix.det_diagonal, isUnit_iff_exists_inv]
  exact ⟨∏ i, C (d i)⁻¹, Finset.prod_mul_distrib.symm.trans (Finset.prod_eq_one fun i _ =>
    (QuadraticAlgebra.C_mul _ _).symm.trans (congrArg C (mul_inv_cancel₀ (hd i))))⟩
private theorem rat_hsig {m : ℕ} (d : Fin m → ℚ) : hermitianSig (Matrix.diagonal (C ∘ d) : Matrix
    (Fin m) (Fin m) (QuadraticAlgebra ℚ (-1) 0)) = ∑ i : Fin m, if 0 < d i then 1 else if d i < 0
    then -1 else 0 := by
  rw [hermitianSig, sylvesterSig_hermDiag (zero_lt_one : (0 : ℚ) < 1) d, Int.mul_ediv_cancel_left _
    (by norm_num)]
/-- Ground evaluation for `definiteDualPair` (`m = 2, r = 2`, Maslov index `8`). -/
theorem definiteDualPair_maslov : IsNondegenerateDualPair definiteDualPair ∧ maslovIndex (traceForm
    definiteDualPair) (inducedLag 2 (unitaryGraph (0 : Matrix (Fin 2) (Fin 2) _))) (inducedLag 2
    (unitaryGraph (Matrix.diagonal (C ∘ ![(1 : ℚ), 3])))) (inducedLag 2 (unitaryVertical 2 ℚ (-1)))
    = 8 := by
  refine ⟨rat_nondeg rfl (by decide) (isSkewHermitian_splitSkewGram 2 ℚ (-1)), ?_⟩
  rw [definiteDualPair, unitary_maslovIndex_graph (zero_lt_one : (0 : ℚ) < 1) (Q := 1) (by simp) (d
    := ![(2 : ℚ), 3]) (by simp) Matrix.isHermitian_zero (herm_rdiag _) (QT := 1) (by simp) (dT :=
    ![(1 : ℚ), 3]) (by simp), sub_zero, rat_hsig, rat_hsig, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num
/-- Local existence of a nondegenerate `UnitaryDualPair` over `ℚ`. -/
theorem exists_isNondegenerateDualPair : ∃ P : UnitaryDualPair 2 4 ℚ (-1), IsNondegenerateDualPair P
    := ⟨definiteDualPair, definiteDualPair_maslov.1⟩
/-- Witt-triviality on `splitDualPair`: induced triples vanish while rank-1 gives `6`. -/
theorem splitDualPair_sharpness : IsNondegenerateDualPair splitDualPair ∧ (∀ L₁ L₂ L₃ : Submodule
    (QuadraticAlgebra ℚ (-1) 0) (Fin 6 → QuadraticAlgebra ℚ (-1) 0), maslovIndex (traceForm
    splitDualPair) (inducedLag 2 L₁) (inducedLag 2 L₂) (inducedLag 2 L₃) = 0) ∧ maslovIndex
    (baseUnitaryForm splitDualPair.skewGram) ((unitaryGraph (0 : Matrix (Fin 3) (Fin 3)
    _)).restrictScalars ℚ) ((unitaryGraph (Matrix.diagonal (C ∘ ![(1 : ℚ), 2, 3]))).restrictScalars
    ℚ) ((unitaryVertical 3 ℚ (-1)).restrictScalars ℚ) = 6 := by
  refine ⟨rat_nondeg rfl (by decide) (isSkewHermitian_splitSkewGram 3 ℚ (-1)), fun _ _ _ => ?_, ?_⟩
  · rw [unitary_maslovIndex_eq_mul (zero_lt_one : (0 : ℚ) < 1) _ (Q := 1) (by simp) (d := ![(1 : ℚ),
      -1]) (by simp [splitDualPair]), show splitDualPair.hermitianGram = Matrix.diagonal (C ∘ ![(1 :
      ℚ), -1]) from rfl, rat_hsig, Fin.sum_univ_two]
    norm_num
  · rw [show splitDualPair.skewGram = splitSkewGram 3 ℚ (-1) from rfl, baseUnitaryForm_maslovIndex
      (zero_lt_one : (0 : ℚ) < 1) Matrix.isHermitian_zero (herm_rdiag _) (QT := 1) (by simp) (dT :=
      ![(1 : ℚ), 2, 3]) (by simp), sub_zero, rat_hsig, Fin.sum_univ_three]
    norm_num
/-- Ground evaluation for `indefiniteDualPair` (`m = 3, r = 2`, Maslov index `-4`). -/
theorem indefiniteDualPair_maslov : IsNondegenerateDualPair indefiniteDualPair ∧ maslovIndex
    (traceForm indefiniteDualPair) (inducedLag 3 (unitaryGraph (0 : Matrix (Fin 2) (Fin 2) _)))
    (inducedLag 3 (unitaryGraph (Matrix.diagonal (C ∘ ![(1 : ℚ), 3])))) (inducedLag 3
    (unitaryVertical 2 ℚ (-1))) = -4 := by
  have hSk := isSkewHermitian_splitSkewGram 2 ℚ (-1)
  refine ⟨rat_nondeg rfl (by decide) ⟨(Matrix.conjTranspose_neg _).trans (congrArg Neg.neg hSk.1),
    (Matrix.det_neg (splitSkewGram 2 ℚ (-1))).symm ▸ (isUnit_neg_one.pow _).mul hSk.2⟩, ?_⟩
  have hneg : baseUnitaryForm indefiniteDualPair.skewGram = (-1 : ℚ) • baseUnitaryForm
    (splitSkewGram 2 ℚ (-1)) := LinearMap.ext fun _ => LinearMap.ext fun _ => by
      simp [indefiniteDualPair, baseUnitaryForm, Matrix.neg_mulVec]
  rw [unitary_maslovIndex_eq_mul (zero_lt_one : (0 : ℚ) < 1) _ (Q := 1) (by simp) (d := ![(1 : ℚ),
    2, -1]) (by simp [indefiniteDualPair]), hneg, maslovIndex_smul (-1 : ℚ),
    baseUnitaryForm_maslovIndex (zero_lt_one : (0 : ℚ) < 1) Matrix.isHermitian_zero (herm_rdiag _)
    (QT := 1) (by simp) (dT := ![(1 : ℚ), 3]) (by simp), sub_zero, show
    indefiniteDualPair.hermitianGram = Matrix.diagonal (C ∘ ![(1 : ℚ), 2, -1]) from rfl, rat_hsig,
    rat_hsig, Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num
/-- Metaplectic Weil cocycle factor `ζ ^ maslovIndex ω L₁ L₂ L₃ : Aˣ`. -/
noncomputable def weilFactor {A F W : Type*} [CommRing A] [CommRing F] [LinearOrder F] [AddCommGroup
    W] [Module F W] (ζ : Aˣ) (ω : BilinForm F W) (L₁ L₂ L₃ : Submodule F W) : Aˣ := ζ ^ maslovIndex
    ω L₁ L₂ L₃
/-- Multiplicative four-Lagrangian 2-cocycle law for `weilFactor`. -/
theorem weilFactor_chain_cocycle {A F W : Type*} [CommRing A] [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [AddCommGroup W] [Module F W] [FiniteDimensional F W] (ζ : Aˣ) {ω :
    BilinForm F W} (hω : IsSymplecticForm ω) {L₁ L₂ L₃ L₄ : Submodule F W} (hL₁ : IsLagrangian ω L₁)
    (hL₂ : IsLagrangian ω L₂) (hL₃ : IsLagrangian ω L₃) (hL₄ : IsLagrangian ω L₄) : weilFactor ζ ω
    L₁ L₂ L₃ * weilFactor ζ ω L₁ L₃ L₄ = weilFactor ζ ω L₁ L₂ L₄ * weilFactor ζ ω L₂ L₃ L₄ := by
  simp only [weilFactor, ← zpow_add]
  exact congrArg _ (by linarith [maslovIndex_chain_cocycle hω hL₁ hL₂ hL₃ hL₄])
/-- Antisymmetry inversion law for `weilFactor` under swapping the first two submodules. -/
theorem weilFactor_swap12 {A F W : Type*} [CommRing A] [CommRing F] [LinearOrder F] [AddCommGroup W]
    [Module F W] (ζ : Aˣ) {ω : BilinForm F W} (halt : ω.IsAlt) (L₁ L₂ L₃ : Submodule F W) :
    weilFactor ζ ω L₂ L₁ L₃ = (weilFactor ζ ω L₁ L₂ L₃)⁻¹ := (congrArg (ζ ^ ·) (maslovIndex_swap12
    halt L₁ L₂ L₃)).trans (zpow_neg ζ _)
/-- Eight-root periodicity of `weilFactor` when `ζ ^ 8 = 1`. -/
theorem weilFactor_mod_eight {A F W : Type*} [CommRing A] [CommRing F] [LinearOrder F] [AddCommGroup
    W] [Module F W] {ζ : Aˣ} (hζ : ζ ^ 8 = 1) (ω : BilinForm F W) (L₁ L₂ L₃ : Submodule F W) {k : ℤ}
    (hk : (8 : ℤ) ∣ maslovIndex ω L₁ L₂ L₃ - k) : weilFactor ζ ω L₁ L₂ L₃ = ζ ^ k := by
  rcases hk with ⟨q, hq⟩
  rw [weilFactor, (show maslovIndex ω L₁ L₂ L₃ = k + (8 : ℕ) * q by omega), zpow_add, zpow_mul,
    zpow_natCast, hζ, one_zpow, mul_one]
/-- Fourth-root reduction and Witt-triviality for induced unitary Weil factors when `ζ ^ 8 = 1`. -/
theorem unitary_weilFactor_pow_four {m r : ℕ} {A F : Type*} [CommRing A] [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {κ : F} (hκ : 0 < κ) {ζ : Aˣ} (hζ : ζ ^ 8 = 1) {H Q : Matrix (Fin m)
    (Fin m) (QuadraticAlgebra F (-κ) 0)} (hQu : IsUnit Q.det) {d : Fin m → F} (hQd : Qᴴ * H * Q =
    Matrix.diagonal (C ∘ d)) {T₁ T₂ : Matrix (Fin r) (Fin r) (QuadraticAlgebra F (-κ) 0)} (hT₁ :
    T₁.IsHermitian) (hT₂ : T₂.IsHermitian) {QT : Matrix (Fin r) (Fin r) (QuadraticAlgebra F (-κ) 0)}
    (hQTu : IsUnit QT.det) {dT : Fin r → F} (hQTd : QTᴴ * (T₂ - T₁) * QT = Matrix.diagonal (C ∘ dT))
    : weilFactor ζ (traceForm ⟨H, splitSkewGram r F (-κ)⟩) (inducedLag m (unitaryGraph T₁))
    (inducedLag m (unitaryGraph T₂)) (inducedLag m (unitaryVertical r F (-κ))) ^ 4 = 1 ∧
    (hermitianSig H = 0 → weilFactor ζ (traceForm ⟨H, splitSkewGram r F (-κ)⟩) (inducedLag m
    (unitaryGraph T₁)) (inducedLag m (unitaryGraph T₂)) (inducedLag m (unitaryVertical r F (-κ))) =
    1) := by
  have hfac := unitary_maslovIndex_graph hκ hQu hQd hT₁ hT₂ hQTu hQTd
  refine ⟨?_, fun hz => by rw [weilFactor, hfac, hz, mul_zero, zero_mul, zpow_zero]⟩
  rw [weilFactor, hfac, ← zpow_natCast _ 4, ← zpow_mul, show ((4 : ℕ) : ℤ) = 4 from rfl, (by ring :
    (2 * hermitianSig H * hermitianSig (T₂ - T₁)) * (4 : ℤ) = ((8 : ℕ) : ℤ) * (hermitianSig H *
    hermitianSig (T₂ - T₁))), zpow_mul, zpow_natCast, hζ, one_zpow]
end RepresentationTheory.ClassicalGroups.TripleMaslovSignature
