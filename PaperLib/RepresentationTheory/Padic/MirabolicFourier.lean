module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Finite-Sum Nonarchimedean Fourier Projections on `F^d`

This module develops purely algebraic, measure-free finite-sum Fourier projections `fourierProj`
for smooth representations of the additive group `F^d` over a nonarchimedean local field `F`.

Given a smooth nontrivial unitary additive character `ψ : AddChar F ℂ` and a smooth linear action
`α : (Fin d → F) → (W →ₗ[ℂ] W)` on a complex vector space `W`, for every compact open additive
subgroup `L ≤ (Fin d → F)` and frequency `ξ : Fin d → F`, we define the finite-average projector
`fourierProj L ξ w = [L : L₀]⁻¹ • ∑_{v ∈ L / L₀} ψ (-(ξ ⬝ᵥ v)) • α v w`
(independent of any sufficiently small open subgroup `L₀ ≤ L`), and establish:

* Exact lattice duality `dualLattice ψ (localLatticeBox F d n) = localLatticeBox F d (c - n)` and
  biduality for `GL_d(F)`-translates of coordinate lattices;
* Nondegenerate finite abelian pairing cardinality equality `|A| = |B|` and character
  orthogonality via elementary finite-dimensional linear algebra;
* Exact partition-of-unity refinement
  `fourierProj L₁ ξ w = ∑_{η ∈ L₁^⊥ / L₂^⊥} fourierProj L₂ (ξ + η) w`;
* `GL_d(F)`-covariance `U_g (fourierProj L ξ w) = fourierProj (g • L) (ξ · g⁻¹) (U_g w)`;
* Compatibility with `(F^d, ψ_{e_last})`-twisted linear functionals `ℓ`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n, F)`, where `F` is a
  non-archimedean local field*, Uspekhi Mat. Nauk **31** (1976), no. 3, 5–70, §3.
-/

public section

namespace PaperLib

namespace PadicReductive

open scoped Matrix MatrixGroups Valuation Pointwise
open TauCeti

universe u v

/-! ### 1. Nondegenerate finite abelian pairings: orthogonality and `|A| = |B|` -/

section FinitePairing

private lemma finite_pairing_sum_right {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [DecidableEq A] [Fintype B] (e : A → B → ℂ)
    (he_addR : ∀ a b₁ b₂, e a (b₁ + b₂) = e a b₁ * e a b₂)
    (he_zeroL : ∀ b, e 0 b = 1)
    (hndL : ∀ a, (∀ b, e a b = 1) → a = 0) (a : A) :
    ∑ b : B, e a b = if a = 0 then (Fintype.card B : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [he_zeroL]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    have hnot : ¬ ∀ b : B, e a b = 1 := fun h ↦ ha (hndL a h)
    push Not at hnot
    obtain ⟨b₀, hb₀⟩ := hnot
    have hshift : e a b₀ * ∑ b : B, e a b = ∑ b : B, e a b := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft b₀) _ _ fun b ↦ ?_
      exact (he_addR a b₀ b).symm
    have h0 : (e a b₀ - 1) * ∑ b : B, e a b = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hb₀)

private lemma finite_pairing_sum_left {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [DecidableEq B] [Fintype A] (e : A → B → ℂ)
    (he_addL : ∀ a₁ a₂ b, e (a₁ + a₂) b = e a₁ b * e a₂ b)
    (he_zeroR : ∀ a, e a 0 = 1)
    (hndR : ∀ b, (∀ a, e a b = 1) → b = 0) (b : B) :
    ∑ a : A, e a b = if b = 0 then (Fintype.card A : ℂ) else 0 :=
  finite_pairing_sum_right (fun y x ↦ e x y) (fun y x₁ x₂ ↦ he_addL x₁ x₂ y) he_zeroR hndR b

private lemma finite_pairing_card_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (e : A → B → ℂ)
    (he_addL : ∀ a₁ a₂ b, e (a₁ + a₂) b = e a₁ b * e a₂ b)
    (he_addR : ∀ a b₁ b₂, e a (b₁ + b₂) = e a b₁ * e a b₂)
    (he_zeroL : ∀ b, e 0 b = 1) (he_zeroR : ∀ a, e a 0 = 1)
    (hndL : ∀ a, (∀ b, e a b = 1) → a = 0)
    (hndR : ∀ b, (∀ a, e a b = 1) → b = 0) :
    Fintype.card A = Fintype.card B := by
  classical
  have hnegL : ∀ a b, e (-a) b * e a b = 1 := fun a b ↦ by
    rw [← he_addL, neg_add_cancel, he_zeroL]
  have hneg_swap : ∀ a b, e (-a) b = e a (-b) := fun a b ↦ by
    have h1 : e a (-b) * e a b = 1 := by rw [← he_addR, neg_add_cancel, he_zeroR]
    have h2 : e a b ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at h1; exact zero_ne_one h1
    exact mul_right_cancel₀ h2 ((hnegL a b).trans h1.symm)
  let T : (B → ℂ) →ₗ[ℂ] (A → ℂ) :=
    { toFun f a := ∑ b : B, e a b * f b
      map_add' f₁ f₂ := funext fun a ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' c f := funext fun a ↦ by
        simp [Finset.mul_sum, mul_left_comm] }
  let S : (A → ℂ) →ₗ[ℂ] (B → ℂ) :=
    { toFun g b := ∑ a : A, e (-a) b * g a
      map_add' g₁ g₂ := funext fun b ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' c g := funext fun b ↦ by
        simp [Finset.mul_sum, mul_left_comm] }
  have hST : ∀ f : B → ℂ, S (T f) = (Fintype.card A : ℂ) • f := fun f ↦ funext fun b ↦ by
    change ∑ a : A, e (-a) b * (∑ b' : B, e a b' * f b') = (Fintype.card A : ℂ) * f b
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ b' : B, ∑ a : A, e (-a) b * (e a b' * f b') =
        (if b' - b = 0 then (Fintype.card A : ℂ) else 0) * f b' := fun b' ↦ by
      rw [← finite_pairing_sum_left e he_addL he_zeroR hndR (b' - b), Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mul_assoc, hneg_swap, ← he_addR, show -b + b' = b' - b by abel]
    simp_rw [hterm]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      have hne : b' - b ≠ 0 := sub_ne_zero.mpr hb'
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hTS : ∀ g : A → ℂ, T (S g) = (Fintype.card B : ℂ) • g := fun g ↦ funext fun a ↦ by
    change ∑ b : B, e a b * (∑ a' : A, e (-a') b * g a') = (Fintype.card B : ℂ) * g a
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ a' : A, ∑ b : B, e a b * (e (-a') b * g a') =
        (if a - a' = 0 then (Fintype.card B : ℂ) else 0) * g a' := fun a' ↦ by
      rw [← finite_pairing_sum_right e he_addR he_zeroL hndL (a - a'), Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← mul_assoc, ← he_addL, ← sub_eq_add_neg]
    simp_rw [hterm]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      have hne : a - a' ≠ 0 := sub_ne_zero.mpr ha'.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hT_inj : Function.Injective T := by
    intro f₁ f₂ h
    have h1 : (Fintype.card A : ℂ) • f₁ = (Fintype.card A : ℂ) • f₂ := by
      rw [← hST f₁, ← hST f₂, h]
    have hcard : (Fintype.card A : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
    exact smul_right_injective (B → ℂ) hcard h1
  have hS_inj : Function.Injective S := by
    intro g₁ g₂ h
    have h1 : (Fintype.card B : ℂ) • g₁ = (Fintype.card B : ℂ) • g₂ := by
      rw [← hTS g₁, ← hTS g₂, h]
    have hcard : (Fintype.card B : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
    exact smul_right_injective (A → ℂ) hcard h1
  have hle1 : Fintype.card B ≤ Fintype.card A := by
    have h := LinearMap.finrank_le_finrank_of_injective hT_inj
    simpa [Module.finrank_pi] using h
  have hle2 : Fintype.card A ≤ Fintype.card B := by
    have h := LinearMap.finrank_le_finrank_of_injective hS_inj
    simpa [Module.finrank_pi] using h
  exact le_antisymm hle2 hle1

end FinitePairing

/-! ### 2. Lattice duality on `F^d` and `GL_d(F)`-translates -/

section LatticeDuality

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The `ψ`-orthogonal dual additive subgroup `L^⊥ = {ξ ∈ F^d | ∀ v ∈ L, ψ (ξ ⬝ᵥ v) = 1}`. -/
def dualLattice {d : ℕ} (ψ : AddChar F ℂ) (L : AddSubgroup (Fin d → F)) :
    AddSubgroup (Fin d → F) where
  carrier := {ξ : Fin d → F | ∀ v ∈ L, ψ (ξ ⬝ᵥ v) = 1}
  zero_mem' v _ := by simp
  add_mem' {ξ₁ ξ₂} h₁ h₂ v hv := by
    rw [add_dotProduct, AddChar.map_add_eq_mul, h₁ v hv, h₂ v hv, mul_one]
  neg_mem' {ξ} h v hv := by
    have h0 : ψ (-(ξ ⬝ᵥ v)) * ψ (ξ ⬝ᵥ v) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    rw [neg_dotProduct]
    rwa [h v hv, mul_one] at h0

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_dualLattice_iff {d : ℕ} {ψ : AddChar F ℂ} {L : AddSubgroup (Fin d → F)}
    {ξ : Fin d → F} :
    ξ ∈ dualLattice ψ L ↔ ∀ v ∈ L, ψ (ξ ⬝ᵥ v) = 1 := Iff.rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem dualLattice_antitone {d : ℕ} {ψ : AddChar F ℂ} {L₁ L₂ : AddSubgroup (Fin d → F)}
    (hle : L₁ ≤ L₂) : dualLattice ψ L₂ ≤ dualLattice ψ L₁ :=
  fun _ hξ v hv ↦ hξ v (hle hv)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem le_dualLattice_dualLattice {d : ℕ} {ψ : AddChar F ℂ} (L : AddSubgroup (Fin d → F)) :
    L ≤ dualLattice ψ (dualLattice ψ L) := fun v hv ξ hξ ↦ by
  rw [dotProduct_comm]; exact hξ v hv

/-- Exact `ψ`-dual of the coordinate lattice `localLatticeBox F d n` is
`localLatticeBox F d (c - n)` where `c` is the conductor of `ψ`. -/
theorem dualLattice_localLatticeBox {d : ℕ} {ψ : AddChar F ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ valuationBall F c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall F (c - 1), ψ x₀ ≠ 1) (n : ℤ) :
    dualLattice ψ (localLatticeBox F d n) = localLatticeBox F d (c - n) := by
  ext ξ
  rw [mem_dualLattice_iff]
  refine ⟨fun hξ ↦ mem_localLatticeBox_iff.mpr fun i ↦ ?_, fun hξ v hv ↦ ?_⟩
  · by_contra hξi
    have hξi_ne : ξ i ≠ 0 := fun h0 ↦ hξi (h0 ▸ zero_mem_valuationBall _)
    set k : ℤ := (normalizedValuation F (Units.mk0 (ξ i) hξi_ne)).toAdd
    have hk_lt : k < c - n := by
      by_contra hge; push Not at hge; refine hξi (Or.inr ?_)
      have hc := normalizedValuationWithZero_coe (Units.mk0 (ξ i) hξi_ne)
      rw [Units.val_mk0] at hc
      rw [hc, ← ofAdd_toAdd (normalizedValuation F (Units.mk0 (ξ i) hξi_ne)),
        ← WithZero.exp_eq_coe_ofAdd]
      exact WithZero.exp_le_exp.mpr hge
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hc_nontriv
    set u : F := x₀ * ((Units.mk0 (ξ i) hξi_ne)⁻¹ : Fˣ)
    have hinv_mem : (((Units.mk0 (ξ i) hξi_ne)⁻¹ : Fˣ) : F) ∈ valuationBall F (-k) := by
      rw [mem_valuationBall_iff]; right
      rw [normalizedValuationWithZero_coe, map_inv, ← ofAdd_toAdd (normalizedValuation F _),
        ← ofAdd_neg, ← WithZero.exp_eq_coe_ofAdd]
    have hu_mem : u ∈ valuationBall F n :=
      (mul_mem_valuationBall hx₀_mem hinv_mem).imp id
        (WithZero.exp_le_exp.mpr (by omega : n ≤ (c - 1) + (-k))).trans
    have hsingle : Pi.single i u ∈ localLatticeBox F d n :=
      mem_localLatticeBox_iff.mpr fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa using hu_mem
        · rw [Pi.single_eq_of_ne hji]; exact zero_mem_valuationBall n
    have heval := hξ (Pi.single i u) hsingle
    rw [dotProduct_single, mul_comm, show u * ξ i = x₀ by
      dsimp only [u]; rw [mul_assoc]
      change x₀ * (((Units.mk0 (ξ i) hξi_ne)⁻¹ : Fˣ) * (Units.mk0 (ξ i) hξi_ne : Fˣ) : F) = x₀
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]] at heval
    exact hx₀_ne heval
  · refine hc_triv _ (show (∑ i : Fin d, ξ i * v i) ∈ valuationBallAddSubgroup F c from
      sum_mem fun i _ ↦ ?_)
    have hxy := mul_mem_valuationBall (mem_localLatticeBox_iff.mp hξ i)
      (mem_localLatticeBox_iff.mp hv i)
    rwa [show (c - n) + n = c by ring] at hxy

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma gl_inv_mul_val {d : ℕ} (g : GL (Fin d) F) : g⁻¹.val * g.val = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma gl_mul_inv_val {d : ℕ} (g : GL (Fin d) F) : g.val * g⁻¹.val = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma continuous_mulVec_const {d : ℕ} (M : Matrix (Fin d) (Fin d) F) :
    Continuous (fun x : Fin d → F ↦ M.mulVec x) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun x : Fin d → F ↦ ∑ j : Fin d, M i j * x j)
  fun_prop

/-- Left `GL_d(F)`-translate `g • L = {g v | v ∈ L}` of an additive subgroup `L ≤ F^d`. -/
def mapLattice {d : ℕ} (g : GL (Fin d) F) (L : AddSubgroup (Fin d → F)) :
    AddSubgroup (Fin d → F) :=
  L.map (Matrix.mulVecLin g.val).toAddMonoidHom

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp] theorem mem_mapLattice_iff {d : ℕ} {g : GL (Fin d) F} {L : AddSubgroup (Fin d → F)}
    {x : Fin d → F} :
    x ∈ mapLattice g L ↔ g⁻¹.val.mulVec x ∈ L := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    change g⁻¹.val.mulVec (g.val.mulVec v) ∈ L
    rw [Matrix.mulVec_mulVec, gl_inv_mul_val, Matrix.one_mulVec]
    exact hv
  · intro hx
    refine ⟨g⁻¹.val.mulVec x, hx, ?_⟩
    change g.val.mulVec (g⁻¹.val.mulVec x) = x
    rw [Matrix.mulVec_mulVec, gl_mul_inv_val, Matrix.one_mulVec]

theorem isOpen_mapLattice {d : ℕ} (g : GL (Fin d) F) {L : AddSubgroup (Fin d → F)}
    (hL : IsOpen (L : Set (Fin d → F))) :
    IsOpen (mapLattice g L : Set (Fin d → F)) := by
  have hpre : (mapLattice g L : Set (Fin d → F)) =
      (fun x : Fin d → F ↦ g⁻¹.val.mulVec x) ⁻¹' (L : Set (Fin d → F)) := by
    ext x; exact mem_mapLattice_iff
  rw [hpre]
  exact hL.preimage (continuous_mulVec_const g⁻¹.val)

theorem isCompact_mapLattice {d : ℕ} (g : GL (Fin d) F) {L : AddSubgroup (Fin d → F)}
    (hL : IsCompact (L : Set (Fin d → F))) :
    IsCompact (mapLattice g L : Set (Fin d → F)) := by
  have himg : (mapLattice g L : Set (Fin d → F)) =
      (fun x : Fin d → F ↦ g.val.mulVec x) '' (L : Set (Fin d → F)) := rfl
  rw [himg]
  exact hL.image (continuous_mulVec_const g.val)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp] theorem mem_dualLattice_mapLattice_iff {d : ℕ} {ψ : AddChar F ℂ} (g : GL (Fin d) F)
    (L : AddSubgroup (Fin d → F)) (ξ : Fin d → F) :
    ξ ∈ dualLattice ψ (mapLattice g L) ↔ ξ ᵥ* g.val ∈ dualLattice ψ L := by
  rw [mem_dualLattice_iff, mem_dualLattice_iff]
  constructor
  · intro h v hv
    have := h (g.val.mulVec v) ⟨v, hv, rfl⟩
    rwa [Matrix.dotProduct_mulVec] at this
  · rintro h x ⟨v, hv, rfl⟩
    change ψ (ξ ⬝ᵥ g.val.mulVec v) = 1
    rw [Matrix.dotProduct_mulVec]
    exact h v hv

theorem dualLattice_dualLattice_mapLattice_localLatticeBox {d : ℕ} {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (g : GL (Fin d) F) (n : ℤ) :
    dualLattice ψ (dualLattice ψ (mapLattice g (localLatticeBox F d n))) =
      mapLattice g (localLatticeBox F d n) := by
  obtain ⟨c, hc_triv, hc_nontriv⟩ := hψ.exists_conductor
  ext x
  rw [mem_dualLattice_iff, mem_mapLattice_iff]
  constructor
  · intro hx
    rw [← show localLatticeBox F d (c - (c - n)) = localLatticeBox F d n by
      congr 1; ring]
    rw [← dualLattice_localLatticeBox hc_triv hc_nontriv (c - n), mem_dualLattice_iff]
    intro η hη
    have hη' : η ᵥ* g⁻¹.val ∈ dualLattice ψ (mapLattice g (localLatticeBox F d n)) := by
      rw [mem_dualLattice_mapLattice_iff, Matrix.vecMul_vecMul, gl_inv_mul_val,
        Matrix.vecMul_one, dualLattice_localLatticeBox hc_triv hc_nontriv n]
      exact hη
    have h1 := hx (η ᵥ* g⁻¹.val) hη'
    rwa [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm] at h1
  · intro hx ξ hξ
    rw [mem_dualLattice_mapLattice_iff] at hξ
    have h1 := hξ (g⁻¹.val.mulVec x) hx
    rwa [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, gl_mul_inv_val,
      Matrix.one_mulVec, dotProduct_comm] at h1

theorem isOpen_dualLattice_of_isCompact {d : ℕ} {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) {L : AddSubgroup (Fin d → F)}
    (hLc : IsCompact (L : Set (Fin d → F))) :
    IsOpen (dualLattice ψ L : Set (Fin d → F)) := by
  obtain ⟨c, hc_triv, hc_nontriv⟩ := hψ.exists_conductor
  have hcov : (L : Set (Fin d → F)) ⊆ ⋃ m : ℤ, (localLatticeBox F d m : Set (Fin d → F)) :=
    fun x _ ↦ Set.mem_iUnion.mpr (exists_mem_localLatticeBox x)
  obtain ⟨s, hs⟩ := hLc.elim_finite_subcover (fun m : ℤ ↦ (localLatticeBox F d m : Set (Fin d → F)))
    (fun m ↦ isOpen_localLatticeBox d m) hcov
  let m₀ : ℤ := if hne : s.Nonempty then s.inf' hne id else 0
  have hL_le : L ≤ localLatticeBox F d m₀ := by
    intro x hx
    have hmem := hs hx
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem
    obtain ⟨m, hms, hxm⟩ := hmem
    have hne : s.Nonempty := ⟨m, hms⟩
    have hm_le : m₀ ≤ m := by
      rw [show m₀ = s.inf' hne id by simp [m₀, hne]]
      exact Finset.inf'_le id hms
    exact localLatticeBox_antitone d hm_le hxm
  have hsub : localLatticeBox F d (c - m₀) ≤ dualLattice ψ L := by
    rw [← dualLattice_localLatticeBox hc_triv hc_nontriv m₀]
    exact dualLattice_antitone hL_le
  have hopen_sub : IsOpen (localLatticeBox F d (c - m₀) : Set (Fin d → F)) :=
    isOpen_localLatticeBox d (c - m₀)
  rw [isOpen_iff_mem_nhds]
  intro ξ hξ
  have htr : IsOpen (ξ +ᵥ (localLatticeBox F d (c - m₀) : Set (Fin d → F))) := hopen_sub.vadd ξ
  refine Filter.mem_of_superset (htr.mem_nhds ⟨0, (localLatticeBox F d (c - m₀)).zero_mem,
    by simp⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact (dualLattice ψ L).add_mem hξ (hsub hu)

theorem isCompact_dualLattice_of_isOpen {d : ℕ} {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) {L : AddSubgroup (Fin d → F)}
    (hLo : IsOpen (L : Set (Fin d → F))) :
    IsCompact (dualLattice ψ L : Set (Fin d → F)) := by
  obtain ⟨c, hc_triv, hc_nontriv⟩ := hψ.exists_conductor
  obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero (hLo.mem_nhds L.zero_mem)
  have hle : dualLattice ψ L ≤ localLatticeBox F d (c - m) := by
    rw [← dualLattice_localLatticeBox hc_triv hc_nontriv m]
    exact dualLattice_antitone hm
  have hcl : IsClosed (dualLattice ψ L : Set (Fin d → F)) := by
    have hset : (dualLattice ψ L : Set (Fin d → F)) =
        ⋂ v : L, (fun ξ : Fin d → F ↦ ψ (ξ ⬝ᵥ v.1)) ⁻¹' {1} := by
      ext ξ; simp [mem_dualLattice_iff]
    rw [hset]
    refine isClosed_iInter fun v ↦ isClosed_singleton.preimage ?_
    have hdot : Continuous (fun ξ : Fin d → F ↦ ξ ⬝ᵥ v.1) := by
      change Continuous (fun ξ : Fin d → F ↦ ∑ i : Fin d, ξ i * v.1 i)
      fun_prop
    exact hψ.1.comp hdot
  exact (isCompact_localLatticeBox d (c - m)).of_isClosed_subset hcl hle

/-- Every open subgroup `L₁` of a compact additive subgroup `L₂ ≤ F^d` has finite quotient
`L₂ ⧸ L₁.addSubgroupOf L₂`. -/
theorem finite_quotient_of_isOpen_isCompact {d : ℕ} {L₁ L₂ : AddSubgroup (Fin d → F)}
    (hL₁o : IsOpen (L₁ : Set (Fin d → F))) (hL₂c : IsCompact (L₂ : Set (Fin d → F))) :
    Finite (L₂ ⧸ L₁.addSubgroupOf L₂) := by
  have _ : CompactSpace L₂ := isCompact_iff_compactSpace.mp hL₂c
  have hopen_sub : IsOpen ((L₁.addSubgroupOf L₂ : AddSubgroup L₂) : Set L₂) :=
    hL₁o.preimage continuous_subtype_val
  have _ : DiscreteTopology (L₂ ⧸ L₁.addSubgroupOf L₂) := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have himg : (QuotientAddGroup.mk : L₂ → L₂ ⧸ L₁.addSubgroupOf L₂) ''
        ((L₁.addSubgroupOf L₂ : AddSubgroup L₂) : Set L₂) = {0} := by
      ext y; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientAddGroup.eq_zero_iff x).mpr hx,
        fun hy ↦ hy ▸ ⟨0, (L₁.addSubgroupOf L₂).zero_mem, rfl⟩⟩
    rw [← himg]
    exact QuotientAddGroup.isOpenMap_coe _ hopen_sub
  exact Set.finite_univ_iff.mp (isCompact_univ.finite_of_discrete)

/-- Exact index duality `|L₂ / L₁| = |L₁^⊥ / L₂^⊥|` and character orthogonality for lattices
`L₁ ≤ L₂` with `L₁^{⊥⊥} = L₁`. -/
theorem dualLattice_quotient_card_and_orthog {d : ℕ} {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) {L₁ L₂ : AddSubgroup (Fin d → F)}
    (hL₁o : IsOpen (L₁ : Set (Fin d → F))) (hL₂c : IsCompact (L₂ : Set (Fin d → F)))
    (hbidual : dualLattice ψ (dualLattice ψ L₁) = L₁) :
    Nat.card (L₂ ⧸ L₁.addSubgroupOf L₂) =
      Nat.card (dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁)) ∧
    ∀ [Fintype (dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁))]
      (v : L₂),
      (v.1 ∈ L₁ →
        (∑ q : dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁),
          ψ (-(q.out.1 ⬝ᵥ v.1))) = (Nat.card (L₂ ⧸ L₁.addSubgroupOf L₂) : ℂ)) ∧
      (v.1 ∉ L₁ →
        (∑ q : dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁),
          ψ (-(q.out.1 ⬝ᵥ v.1))) = 0) := by
  classical
  have _ : Finite (L₂ ⧸ L₁.addSubgroupOf L₂) := finite_quotient_of_isOpen_isCompact hL₁o hL₂c
  have hL₂o : IsOpen (dualLattice ψ L₂ : Set (Fin d → F)) := isOpen_dualLattice_of_isCompact hψ hL₂c
  have hL₁c : IsCompact (dualLattice ψ L₁ : Set (Fin d → F)) :=
    isCompact_dualLattice_of_isOpen hψ hL₁o
  have _ : Finite (dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁)) :=
    finite_quotient_of_isOpen_isCompact hL₂o hL₁c
  let A := L₂ ⧸ L₁.addSubgroupOf L₂
  let B := dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁)
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have hwell : ∀ (v₁ v₂ : L₂) (ξ₁ ξ₂ : dualLattice ψ L₁),
      (QuotientAddGroup.mk v₁ : A) = QuotientAddGroup.mk v₂ →
      (QuotientAddGroup.mk ξ₁ : B) = QuotientAddGroup.mk ξ₂ →
      ψ (-(ξ₁.1 ⬝ᵥ v₁.1)) = ψ (-(ξ₂.1 ⬝ᵥ v₂.1)) := by
    intro v₁ v₂ ξ₁ ξ₂ hv hξ
    have hv' : -v₁.1 + v₂.1 ∈ L₁ := by
      simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp hv
    have hξ' : -ξ₁.1 + ξ₂.1 ∈ dualLattice ψ L₂ := by
      simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp hξ
    have hdiff : -(ξ₂.1 ⬝ᵥ v₂.1) = -(ξ₁.1 ⬝ᵥ v₁.1) +
        (-((-ξ₁.1 + ξ₂.1) ⬝ᵥ v₂.1) + -(ξ₁.1 ⬝ᵥ (-v₁.1 + v₂.1))) := by
      simp only [add_dotProduct, dotProduct_add, neg_dotProduct, dotProduct_neg]; ring
    rw [hdiff, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    have h1 : ψ (-((-ξ₁.1 + ξ₂.1) ⬝ᵥ v₂.1)) = 1 := by
      have ha : ψ ((-ξ₁.1 + ξ₂.1) ⬝ᵥ v₂.1) = 1 := hξ' v₂.1 v₂.2
      have hb : ψ (-((-ξ₁.1 + ξ₂.1) ⬝ᵥ v₂.1)) * ψ ((-ξ₁.1 + ξ₂.1) ⬝ᵥ v₂.1) = 1 := by
        rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      rwa [ha, mul_one] at hb
    have h2 : ψ (-(ξ₁.1 ⬝ᵥ (-v₁.1 + v₂.1))) = 1 := by
      have ha : ψ (ξ₁.1 ⬝ᵥ (-v₁.1 + v₂.1)) = 1 := ξ₁.2 (-v₁.1 + v₂.1) hv'
      have hb : ψ (-(ξ₁.1 ⬝ᵥ (-v₁.1 + v₂.1))) * ψ (ξ₁.1 ⬝ᵥ (-v₁.1 + v₂.1)) = 1 := by
        rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      rwa [ha, mul_one] at hb
    rw [h1, h2, mul_one, mul_one]
  let e : A → B → ℂ := fun a b ↦ ψ (-(b.out.1 ⬝ᵥ a.out.1))
  have he_mk : ∀ (v : L₂) (ξ : dualLattice ψ L₁),
      e (QuotientAddGroup.mk v) (QuotientAddGroup.mk ξ) = ψ (-(ξ.1 ⬝ᵥ v.1)) :=
    fun v ξ ↦ hwell _ v _ ξ (QuotientAddGroup.out_eq' _) (QuotientAddGroup.out_eq' _)
  have he_addL : ∀ a₁ a₂ b, e (a₁ + a₂) b = e a₁ b * e a₂ b := fun a₁ a₂ b ↦ by
    obtain ⟨v₁, rfl⟩ := Quotient.exists_rep a₁
    obtain ⟨v₂, rfl⟩ := Quotient.exists_rep a₂
    obtain ⟨ξ, rfl⟩ := Quotient.exists_rep b
    change e (QuotientAddGroup.mk (v₁ + v₂)) (QuotientAddGroup.mk ξ) = _
    rw [he_mk, he_mk, he_mk, AddSubgroup.coe_add, dotProduct_add, neg_add, AddChar.map_add_eq_mul]
  have he_addR : ∀ a b₁ b₂, e a (b₁ + b₂) = e a b₁ * e a b₂ := fun a b₁ b₂ ↦ by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep a
    obtain ⟨ξ₁, rfl⟩ := Quotient.exists_rep b₁
    obtain ⟨ξ₂, rfl⟩ := Quotient.exists_rep b₂
    change e (QuotientAddGroup.mk v) (QuotientAddGroup.mk (ξ₁ + ξ₂)) = _
    rw [he_mk, he_mk, he_mk, AddSubgroup.coe_add, add_dotProduct, neg_add, AddChar.map_add_eq_mul]
  have he_zeroL : ∀ b, e 0 b = 1 := fun b ↦ by
    obtain ⟨ξ, rfl⟩ := Quotient.exists_rep b
    change e (QuotientAddGroup.mk 0) (QuotientAddGroup.mk ξ) = 1
    rw [he_mk]; simp
  have he_zeroR : ∀ a, e a 0 = 1 := fun a ↦ by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep a
    change e (QuotientAddGroup.mk v) (QuotientAddGroup.mk 0) = 1
    rw [he_mk]; simp
  have hndL : ∀ a : A, (∀ b : B, e a b = 1) → a = 0 := fun a ha ↦ by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep a
    change (QuotientAddGroup.mk v : A) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    change v.1 ∈ L₁
    rw [← hbidual, mem_dualLattice_iff]
    intro ξ hξ
    have h1 := ha (QuotientAddGroup.mk ⟨ξ, hξ⟩)
    rw [he_mk] at h1
    have h2 : ψ (-(ξ ⬝ᵥ v.1)) * ψ (ξ ⬝ᵥ v.1) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    rw [h1, one_mul] at h2
    rwa [dotProduct_comm]
  have hndR : ∀ b : B, (∀ a : A, e a b = 1) → b = 0 := fun b hb ↦ by
    obtain ⟨ξ, rfl⟩ := Quotient.exists_rep b
    change (QuotientAddGroup.mk ξ : B) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    change ξ.1 ∈ dualLattice ψ L₂
    rw [mem_dualLattice_iff]
    intro v hv
    have h1 := hb (QuotientAddGroup.mk ⟨v, hv⟩)
    rw [he_mk] at h1
    have h2 : ψ (-(ξ.1 ⬝ᵥ v)) * ψ (ξ.1 ⬝ᵥ v) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    rwa [h1, one_mul] at h2
  have hcard : Fintype.card A = Fintype.card B :=
    finite_pairing_card_eq e he_addL he_addR he_zeroL he_zeroR hndL hndR
  have hnat : Nat.card A = Nat.card B := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard]
  refine ⟨hnat, ?_⟩
  intro instB v
  have hsum := finite_pairing_sum_right e he_addR he_zeroL hndL (QuotientAddGroup.mk v : A)
  have hcongr : ∑ q : B, ψ (-(q.out.1 ⬝ᵥ v.1)) = ∑ q : B, e (QuotientAddGroup.mk v) q := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq := he_mk v q.out
    rw [QuotientAddGroup.out_eq' q] at hq
    exact hq.symm
  have hiff : (QuotientAddGroup.mk v : A) = 0 ↔ v.1 ∈ L₁ := QuotientAddGroup.eq_zero_iff v
  have hcard_eq : (@Fintype.card B ‹Fintype B› : ℂ) =
      (Nat.card (L₂ ⧸ L₁.addSubgroupOf L₂) : ℂ) := by
    rw [← Nat.card_eq_fintype_card, ← hnat]
  rw [Subsingleton.elim instB ‹Fintype B›, hcongr, hsum]
  exact ⟨fun hv ↦ by simp [hiff.mpr hv, hcard_eq], fun hv ↦ by simp [mt hiff.mp hv]⟩

end LatticeDuality

/-! ### 3. Finite-sum Fourier projections for smooth `F^d`-representations -/

section FourierProjections

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Auxiliary finite-average Fourier projector over `L / L₀`. -/
noncomputable def fourierProjAux {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    (α : (Fin d → F) → W →ₗ[ℂ] W) (ψ : AddChar F ℂ)
    (L L₀ : AddSubgroup (Fin d → F))
    [Fintype (L ⧸ L₀.addSubgroupOf L)] (ξ : Fin d → F) (w : W) : W :=
  ((Fintype.card (L ⧸ L₀.addSubgroupOf L) : ℂ)⁻¹) •
    ∑ q : L ⧸ L₀.addSubgroupOf L, ψ (-(ξ ⬝ᵥ q.out.1)) • α q.out.1 w

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Independence of `fourierProjAux` from the choice of coset representatives when `L₀` fixes `w`
and lies in `ker (v ↦ ψ (ξ ⬝ᵥ v))`. -/
private lemma fourierProjAux_term_eq {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {α : (Fin d → F) → W →ₗ[ℂ] W}
    (hα_add : ∀ x y, α (x + y) = α x ∘ₗ α y)
    {ψ : AddChar F ℂ} {L L₀ : AddSubgroup (Fin d → F)} {ξ : Fin d → F} {w : W}
    (hfix : ∀ v ∈ L₀, α v w = w) (hker : ∀ v ∈ L₀, ψ (ξ ⬝ᵥ v) = 1)
    {x y : L} (hxy : (QuotientAddGroup.mk x : L ⧸ L₀.addSubgroupOf L) = QuotientAddGroup.mk y) :
    ψ (-(ξ ⬝ᵥ x.1)) • α x.1 w = ψ (-(ξ ⬝ᵥ y.1)) • α y.1 w := by
  have hmem : -x.1 + y.1 ∈ L₀ := by
    simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp hxy
  have hy_eq : y.1 = x.1 + (-x.1 + y.1) := by abel
  rw [hy_eq, dotProduct_add, neg_add, AddChar.map_add_eq_mul, hα_add]
  have hψ0 : ψ (-(ξ ⬝ᵥ (-x.1 + y.1))) = 1 := by
    have h1 := hker (-x.1 + y.1) hmem
    have h2 : ψ (-(ξ ⬝ᵥ (-x.1 + y.1))) * ψ (ξ ⬝ᵥ (-x.1 + y.1)) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    rwa [h1, mul_one] at h2
  rw [hψ0, mul_one, LinearMap.comp_apply, hfix (-x.1 + y.1) hmem]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Fiber cardinality for the tower `L₁ ≤ L₀ ≤ L` of finite-index additive subgroups. -/
private lemma quotient_tower_fiber_card {d : ℕ} {L L₀ L₁ : AddSubgroup (Fin d → F)}
    (h10 : L₁ ≤ L₀) (h0L : L₀ ≤ L)
    [DecidableEq (L ⧸ L₀.addSubgroupOf L)]
    [Fintype (L ⧸ L₁.addSubgroupOf L)]
    [Fintype (L₀ ⧸ L₁.addSubgroupOf L₀)] (q₀ : L ⧸ L₀.addSubgroupOf L) :
    let proj : (L ⧸ L₁.addSubgroupOf L) → (L ⧸ L₀.addSubgroupOf L) :=
      QuotientAddGroup.map (L₁.addSubgroupOf L) (L₀.addSubgroupOf L) (AddMonoidHom.id L)
        (fun _ hx ↦ h10 hx)
    (Finset.univ.filter fun q₁ ↦ proj q₁ = q₀).card =
      Fintype.card (L₀ ⧸ L₁.addSubgroupOf L₀) := by
  classical
  intro proj
  let e : (L₀ ⧸ L₁.addSubgroupOf L₀) ≃ {q₁ : L ⧸ L₁.addSubgroupOf L // proj q₁ = q₀} :=
    { toFun r :=
        ⟨QuotientAddGroup.mk (q₀.out + ⟨r.out.1, h0L r.out.2⟩), by
          change QuotientAddGroup.mk (q₀.out + ⟨r.out.1, h0L r.out.2⟩) = q₀
          conv_rhs => rw [← QuotientAddGroup.out_eq' q₀]
          refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr ?_)
          change -(q₀.out.1 + r.out.1) + q₀.out.1 ∈ L₀
          have hneg : -r.out.1 ∈ L₀ := L₀.neg_mem r.out.2
          convert hneg using 1; abel⟩
      invFun q₁ :=
        QuotientAddGroup.mk ⟨q₁.1.out.1 - q₀.out.1, by
          have hq : (QuotientAddGroup.mk q₁.1.out : L ⧸ L₀.addSubgroupOf L) =
              QuotientAddGroup.mk q₀.out := by
            have h1 := q₁.2
            rw [← QuotientAddGroup.out_eq' q₁.1] at h1
            exact h1.trans (QuotientAddGroup.out_eq' q₀).symm
          have hmem : -q₀.out.1 + q₁.1.out.1 ∈ L₀ := by
            simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp hq.symm
          convert hmem using 1; abel⟩
      left_inv r := by
        conv_rhs => rw [← QuotientAddGroup.out_eq' r]
        refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr ?_)
        have hm : -(QuotientAddGroup.mk (q₀.out + ⟨r.out.1, h0L r.out.2⟩) :
            L ⧸ L₁.addSubgroupOf L).out.1 + (q₀.out.1 + r.out.1) ∈ L₁ := by
          simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp
            (QuotientAddGroup.out_eq'
              (QuotientAddGroup.mk (q₀.out + ⟨r.out.1, h0L r.out.2⟩) : L ⧸ L₁.addSubgroupOf L))
        change -((QuotientAddGroup.mk (q₀.out + ⟨r.out.1, h0L r.out.2⟩) :
            L ⧸ L₁.addSubgroupOf L).out.1 - q₀.out.1) + r.out.1 ∈ L₁
        convert hm using 1; abel
      right_inv q₁ := by
        apply Subtype.ext
        rw [← QuotientAddGroup.out_eq' q₁.1]
        refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr ?_)
        let d0 : L₀ := ⟨q₁.1.out.1 - q₀.out.1, by
          have hq : (QuotientAddGroup.mk q₁.1.out : L ⧸ L₀.addSubgroupOf L) =
              QuotientAddGroup.mk q₀.out := by
            have h1 := q₁.2
            rw [← QuotientAddGroup.out_eq' q₁.1] at h1
            exact h1.trans (QuotientAddGroup.out_eq' q₀).symm
          have hmem : -q₀.out.1 + q₁.1.out.1 ∈ L₀ := by
            simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp hq.symm
          convert hmem using 1; abel⟩
        have hd : -(QuotientAddGroup.mk d0 : L₀ ⧸ L₁.addSubgroupOf L₀).out.1 + d0.1 ∈ L₁ := by
          simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp
            (QuotientAddGroup.out_eq' (QuotientAddGroup.mk d0 : L₀ ⧸ L₁.addSubgroupOf L₀))
        change -(q₀.out.1 + (QuotientAddGroup.mk d0 : L₀ ⧸ L₁.addSubgroupOf L₀).out.1) +
            q₁.1.out.1 ∈ L₁
        convert hd using 1; dsimp [d0]; abel }
  rw [← Fintype.card_subtype (fun q₁ ↦ proj q₁ = q₀)]
  exact (Fintype.card_congr e).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Invariance of `fourierProjAux` under shrinking `L₁ ≤ L₀ ≤ L`. -/
private lemma fourierProjAux_eq_of_le {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {α : (Fin d → F) → W →ₗ[ℂ] W}
    (hα_add : ∀ x y, α (x + y) = α x ∘ₗ α y)
    {ψ : AddChar F ℂ} {L L₀ L₁ : AddSubgroup (Fin d → F)} (h10 : L₁ ≤ L₀) (h0L : L₀ ≤ L)
    [Fintype (L ⧸ L₀.addSubgroupOf L)] [Fintype (L ⧸ L₁.addSubgroupOf L)]
    {ξ : Fin d → F} {w : W}
    (hfix : ∀ v ∈ L₀, α v w = w) (hker : ∀ v ∈ L₀, ψ (ξ ⬝ᵥ v) = 1) :
    fourierProjAux α ψ L L₁ ξ w = fourierProjAux α ψ L L₀ ξ w := by
  classical
  let proj : (L ⧸ L₁.addSubgroupOf L) → (L ⧸ L₀.addSubgroupOf L) :=
    QuotientAddGroup.map (L₁.addSubgroupOf L) (L₀.addSubgroupOf L) (AddMonoidHom.id L)
      (fun _ hx ↦ h10 hx)
  let _ : Fintype (L₀ ⧸ L₁.addSubgroupOf L₀) :=
    Fintype.ofInjective
      (QuotientAddGroup.map (L₁.addSubgroupOf L₀) (L₁.addSubgroupOf L)
        (AddSubgroup.inclusion h0L) (fun _ hx ↦ hx))
      (by
        intro a b hab
        obtain ⟨x, rfl⟩ := Quotient.exists_rep a
        obtain ⟨y, rfl⟩ := Quotient.exists_rep b
        change QuotientAddGroup.mk (AddSubgroup.inclusion h0L x) =
            QuotientAddGroup.mk (AddSubgroup.inclusion h0L y) at hab
        have hm : -x.1 + y.1 ∈ L₁ := by
          simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp hab
        exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr hm))
  have hfib : ∀ q₀ : L ⧸ L₀.addSubgroupOf L,
      (Finset.univ.filter fun q₁ ↦ proj q₁ = q₀).card =
        Fintype.card (L₀ ⧸ L₁.addSubgroupOf L₀) :=
    quotient_tower_fiber_card h10 h0L
  have hcard_mul : Fintype.card (L ⧸ L₁.addSubgroupOf L) =
      Fintype.card (L ⧸ L₀.addSubgroupOf L) * Fintype.card (L₀ ⧸ L₁.addSubgroupOf L₀) := by
    have h1 : Fintype.card (L ⧸ L₁.addSubgroupOf L) =
        ∑ q₀ : L ⧸ L₀.addSubgroupOf L, (Finset.univ.filter fun q₁ ↦ proj q₁ = q₀).card := by
      rw [← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
    rw [h1]; simp [hfib]
  have hsum : ∑ q₁ : L ⧸ L₁.addSubgroupOf L, ψ (-(ξ ⬝ᵥ q₁.out.1)) • α q₁.out.1 w =
      (Fintype.card (L₀ ⧸ L₁.addSubgroupOf L₀) : ℂ) •
        ∑ q₀ : L ⧸ L₀.addSubgroupOf L, ψ (-(ξ ⬝ᵥ q₀.out.1)) • α q₀.out.1 w := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ ↦ Finset.mem_univ _),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
    have hconst : ∀ q₁ ∈ Finset.univ.filter (fun q ↦ proj q = q₀),
        ψ (-(ξ ⬝ᵥ q₁.out.1)) • α q₁.out.1 w = ψ (-(ξ ⬝ᵥ q₀.out.1)) • α q₀.out.1 w := by
      intro q₁ hq₁
      have hp : proj q₁ = q₀ := (Finset.mem_filter.mp hq₁).2
      apply fourierProjAux_term_eq hα_add hfix hker
      rw [← QuotientAddGroup.out_eq' q₁] at hp
      exact hp.trans (QuotientAddGroup.out_eq' q₀).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib q₀, ← Nat.cast_smul_eq_nsmul ℂ]
  dsimp only [fourierProjAux]
  rw [hsum, hcard_mul, Nat.cast_mul, mul_inv, smul_smul]
  have hne : (Fintype.card (L₀ ⧸ L₁.addSubgroupOf L₀) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Existence of a small open subgroup `L₀ ≤ L` fixing `w` and lying in `ker (v ↦ ψ (ξ ⬝ᵥ v))`. -/
theorem exists_fourier_level {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {α : (Fin d → F) → W →ₗ[ℂ] W}
    (hα_sm : ∀ w : W, ∃ K : AddSubgroup (Fin d → F),
      IsOpen (K : Set (Fin d → F)) ∧ ∀ v ∈ K, α v w = w)
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {L : AddSubgroup (Fin d → F)} (hLo : IsOpen (L : Set (Fin d → F)))
    (ξ : Fin d → F) (w : W) :
    ∃ L₀ : AddSubgroup (Fin d → F),
      L₀ ≤ L ∧ IsOpen (L₀ : Set (Fin d → F)) ∧
      (∀ v ∈ L₀, α v w = w) ∧ (∀ v ∈ L₀, ψ (ξ ⬝ᵥ v) = 1) := by
  obtain ⟨K, hKo, hKfix⟩ := hα_sm w
  obtain ⟨c, hc_triv, _⟩ := hψ.exists_conductor
  obtain ⟨m, hm⟩ := exists_mem_localLatticeBox ξ
  let L₀ : AddSubgroup (Fin d → F) := L ⊓ K ⊓ localLatticeBox F d (c - m)
  refine ⟨L₀, fun _ h ↦ h.1.1,
    ((hLo.inter hKo).inter (isOpen_localLatticeBox d (c - m))),
    fun v hv ↦ hKfix v hv.1.2, fun v hv ↦ ?_⟩
  refine hc_triv _ (show (∑ i : Fin d, ξ i * v i) ∈ valuationBallAddSubgroup F c from
    sum_mem fun i _ ↦ ?_)
  have hxy := mul_mem_valuationBall (mem_localLatticeBox_iff.mp hm i)
    (mem_localLatticeBox_iff.mp hv.2 i)
  rwa [show m + (c - m) = c by ring] at hxy

/-- The finite-sum Fourier projector `P_{L, ξ}(w)` for a smooth `F^d`-action `α`. -/
noncomputable def fourierProjFun {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    (α : (Fin d → F) → W →ₗ[ℂ] W)
    (hα_sm : ∀ w : W, ∃ K : AddSubgroup (Fin d → F),
      IsOpen (K : Set (Fin d → F)) ∧ ∀ v ∈ K, α v w = w)
    (ψ : AddChar F ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (L : AddSubgroup (Fin d → F)) (hLo : IsOpen (L : Set (Fin d → F)))
    (hLc : IsCompact (L : Set (Fin d → F))) (ξ : Fin d → F) (w : W) : W :=
  let L₀ := Classical.choose (exists_fourier_level hα_sm hψ hLo ξ w)
  have hspec := Classical.choose_spec (exists_fourier_level hα_sm hψ hLo ξ w)
  let _ : Finite (L ⧸ L₀.addSubgroupOf L) := finite_quotient_of_isOpen_isCompact hspec.2.1 hLc
  let _ : Fintype (L ⧸ L₀.addSubgroupOf L) := Fintype.ofFinite _
  fourierProjAux α ψ L L₀ ξ w

/-- Evaluation of `fourierProjFun` at any valid open level `L₀ ≤ L`. -/
theorem fourierProjFun_eq_aux {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {α : (Fin d → F) → W →ₗ[ℂ] W}
    (hα_add : ∀ x y, α (x + y) = α x ∘ₗ α y)
    (hα_sm : ∀ w : W, ∃ K : AddSubgroup (Fin d → F),
      IsOpen (K : Set (Fin d → F)) ∧ ∀ v ∈ K, α v w = w)
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {L : AddSubgroup (Fin d → F)} (hLo : IsOpen (L : Set (Fin d → F)))
    (hLc : IsCompact (L : Set (Fin d → F)))
    {L₀ : AddSubgroup (Fin d → F)} (hL₀_le : L₀ ≤ L) (hL₀o : IsOpen (L₀ : Set (Fin d → F)))
    [instF : Fintype (L ⧸ L₀.addSubgroupOf L)]
    {ξ : Fin d → F} {w : W}
    (hfix : ∀ v ∈ L₀, α v w = w) (hker : ∀ v ∈ L₀, ψ (ξ ⬝ᵥ v) = 1) :
    fourierProjFun α hα_sm ψ hψ L hLo hLc ξ w = fourierProjAux α ψ L L₀ ξ w := by
  classical
  dsimp only [fourierProjFun]
  set L₁ := Classical.choose (exists_fourier_level hα_sm hψ hLo ξ w)
  have hspec := Classical.choose_spec (exists_fourier_level hα_sm hψ hLo ξ w)
  let _ : Finite (L ⧸ L₁.addSubgroupOf L) := finite_quotient_of_isOpen_isCompact hspec.2.1 hLc
  let _ : Fintype (L ⧸ L₁.addSubgroupOf L) := Fintype.ofFinite _
  let L₂ : AddSubgroup (Fin d → F) := L₁ ⊓ L₀
  have hL₂o : IsOpen (L₂ : Set (Fin d → F)) := hspec.2.1.inter hL₀o
  have _ : Finite (L ⧸ L₂.addSubgroupOf L) := finite_quotient_of_isOpen_isCompact hL₂o hLc
  let _ : Fintype (L ⧸ L₂.addSubgroupOf L) := Fintype.ofFinite _
  have h1 := fourierProjAux_eq_of_le (L := L) (L₀ := L₁) (L₁ := L₂)
    hα_add inf_le_left hspec.1 hspec.2.2.1 hspec.2.2.2
  have h2 := fourierProjAux_eq_of_le (L := L) (L₀ := L₀) (L₁ := L₂)
    hα_add inf_le_right hL₀_le hfix hker
  exact h1.symm.trans h2

/-- Linearity of `fourierProjFun` as a `ℂ`-linear endomorphism `fourierProj`. -/
noncomputable def fourierProj {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    (α : (Fin d → F) → W →ₗ[ℂ] W)
    (hα_add : ∀ x y, α (x + y) = α x ∘ₗ α y)
    (hα_sm : ∀ w : W, ∃ K : AddSubgroup (Fin d → F),
      IsOpen (K : Set (Fin d → F)) ∧ ∀ v ∈ K, α v w = w)
    (ψ : AddChar F ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (L : AddSubgroup (Fin d → F)) (hLo : IsOpen (L : Set (Fin d → F)))
    (hLc : IsCompact (L : Set (Fin d → F))) (ξ : Fin d → F) : W →ₗ[ℂ] W where
  toFun := fourierProjFun α hα_sm ψ hψ L hLo hLc ξ
  map_add' w₁ w₂ := by
    classical
    obtain ⟨L₁, h1L, h1o, h1fix, h1ker⟩ := exists_fourier_level hα_sm hψ hLo ξ w₁
    obtain ⟨L₂, h2L, h2o, h2fix, _⟩ := exists_fourier_level hα_sm hψ hLo ξ w₂
    let L₀ := L₁ ⊓ L₂
    have h0o : IsOpen (L₀ : Set (Fin d → F)) := h1o.inter h2o
    have _ : Finite (L ⧸ L₀.addSubgroupOf L) := finite_quotient_of_isOpen_isCompact h0o hLc
    let _ : Fintype (L ⧸ L₀.addSubgroupOf L) := Fintype.ofFinite _
    rw [fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc (inf_le_left.trans h1L) h0o
          (fun v hv ↦ by rw [map_add, h1fix v hv.1, h2fix v hv.2]) (fun v hv ↦ h1ker v hv.1),
      fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc (inf_le_left.trans h1L) h0o
          (fun v hv ↦ h1fix v hv.1) (fun v hv ↦ h1ker v hv.1),
      fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc (inf_le_left.trans h1L) h0o
          (fun v hv ↦ h2fix v hv.2) (fun v hv ↦ h1ker v hv.1)]
    dsimp only [fourierProjAux]
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    classical
    obtain ⟨L₀, h0L, h0o, h0fix, h0ker⟩ := exists_fourier_level hα_sm hψ hLo ξ w
    have _ : Finite (L ⧸ L₀.addSubgroupOf L) := finite_quotient_of_isOpen_isCompact h0o hLc
    let _ : Fintype (L ⧸ L₀.addSubgroupOf L) := Fintype.ofFinite _
    rw [fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc h0L h0o
          (fun v hv ↦ by rw [map_smul, h0fix v hv]) h0ker,
      fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc h0L h0o h0fix h0ker]
    dsimp only [fourierProjAux]
    rw [RingHom.id_apply, smul_comm]
    refine congrArg (fun x : W ↦ ((Fintype.card (L ⧸ L₀.addSubgroupOf L) : ℂ)⁻¹) • x) ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, smul_comm]

/-- For every `v₀ ∈ L`, `fourierProj L ξ (α v₀ w) = ψ (ξ ⬝ᵥ v₀) • fourierProj L ξ w`. -/
theorem fourierProj_apply_act {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {α : (Fin d → F) → W →ₗ[ℂ] W}
    (hα_add : ∀ x y, α (x + y) = α x ∘ₗ α y)
    (hα_sm : ∀ w : W, ∃ K : AddSubgroup (Fin d → F),
      IsOpen (K : Set (Fin d → F)) ∧ ∀ v ∈ K, α v w = w)
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {L : AddSubgroup (Fin d → F)} (hLo : IsOpen (L : Set (Fin d → F)))
    (hLc : IsCompact (L : Set (Fin d → F))) (ξ : Fin d → F)
    {v₀ : Fin d → F} (hv₀ : v₀ ∈ L) (w : W) :
    fourierProj α hα_add hα_sm ψ hψ L hLo hLc ξ (α v₀ w) =
      ψ (ξ ⬝ᵥ v₀) • fourierProj α hα_add hα_sm ψ hψ L hLo hLc ξ w := by
  classical
  obtain ⟨L₀, h0L, h0o, h0fix, h0ker⟩ := exists_fourier_level hα_sm hψ hLo ξ w
  have hfix_v0 : ∀ v ∈ L₀, α v (α v₀ w) = α v₀ w := fun v hv ↦ by
    rw [← LinearMap.comp_apply, ← hα_add, add_comm, hα_add, LinearMap.comp_apply, h0fix v hv]
  have _ : Finite (L ⧸ L₀.addSubgroupOf L) := finite_quotient_of_isOpen_isCompact h0o hLc
  let _ : Fintype (L ⧸ L₀.addSubgroupOf L) := Fintype.ofFinite _
  change fourierProjFun α hα_sm ψ hψ L hLo hLc ξ (α v₀ w) =
    ψ (ξ ⬝ᵥ v₀) • fourierProjFun α hα_sm ψ hψ L hLo hLc ξ w
  rw [fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc h0L h0o hfix_v0 h0ker,
    fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc h0L h0o h0fix h0ker]
  dsimp only [fourierProjAux]
  rw [smul_comm]
  refine congrArg (fun x : W ↦ ((Fintype.card (L ⧸ L₀.addSubgroupOf L) : ℂ)⁻¹) • x) ?_
  rw [Finset.smul_sum]
  let s : L ⧸ L₀.addSubgroupOf L := QuotientAddGroup.mk ⟨v₀, hv₀⟩
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun q ↦ ?_
  have heq_q : (QuotientAddGroup.mk (q.out + ⟨v₀, hv₀⟩) : L ⧸ L₀.addSubgroupOf L) =
      QuotientAddGroup.mk (q + s).out := by
    rw [QuotientAddGroup.out_eq']
    change QuotientAddGroup.mk q.out + s = q + s
    rw [QuotientAddGroup.out_eq']
  have hterm := fourierProjAux_term_eq hα_add h0fix h0ker heq_q
  change ψ (-(ξ ⬝ᵥ q.out.1)) • α q.out.1 (α v₀ w) =
    ψ (ξ ⬝ᵥ v₀) • (ψ (-(ξ ⬝ᵥ (q + s).out.1)) • α (q + s).out.1 w)
  rw [← LinearMap.comp_apply, ← hα_add, ← hterm, smul_smul]
  congr 1
  simp only [AddSubgroup.coe_add, dotProduct_add, neg_add, AddChar.map_add_eq_mul]
  have hcancel : ψ (ξ ⬝ᵥ v₀) * ψ (-(ξ ⬝ᵥ v₀)) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  calc ψ (-(ξ ⬝ᵥ q.out.1))
      = (ψ (ξ ⬝ᵥ v₀) * ψ (-(ξ ⬝ᵥ v₀))) * ψ (-(ξ ⬝ᵥ q.out.1)) := by rw [hcancel, one_mul]
    _ = ψ (ξ ⬝ᵥ v₀) * (ψ (-(ξ ⬝ᵥ q.out.1)) * ψ (-(ξ ⬝ᵥ v₀))) := by ring

/-- Left action commutes with `fourierProj` on `v₀ ∈ L`:
`α v₀ (fourierProj L ξ w) = ψ (ξ ⬝ᵥ v₀) • fourierProj L ξ w`. -/
theorem act_fourierProj_of_mem {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {α : (Fin d → F) → W →ₗ[ℂ] W}
    (hα_add : ∀ x y, α (x + y) = α x ∘ₗ α y)
    (hα_sm : ∀ w : W, ∃ K : AddSubgroup (Fin d → F),
      IsOpen (K : Set (Fin d → F)) ∧ ∀ v ∈ K, α v w = w)
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {L : AddSubgroup (Fin d → F)} (hLo : IsOpen (L : Set (Fin d → F)))
    (hLc : IsCompact (L : Set (Fin d → F))) (ξ : Fin d → F)
    {v₀ : Fin d → F} (hv₀ : v₀ ∈ L) (w : W) :
    α v₀ (fourierProj α hα_add hα_sm ψ hψ L hLo hLc ξ w) =
      ψ (ξ ⬝ᵥ v₀) • fourierProj α hα_add hα_sm ψ hψ L hLo hLc ξ w := by
  classical
  obtain ⟨L₀, h0L, h0o, h0fix, h0ker⟩ := exists_fourier_level hα_sm hψ hLo ξ w
  have hfix_v0 : ∀ v ∈ L₀, α v (α v₀ w) = α v₀ w := fun v hv ↦ by
    rw [← LinearMap.comp_apply, ← hα_add, add_comm, hα_add, LinearMap.comp_apply, h0fix v hv]
  have _ : Finite (L ⧸ L₀.addSubgroupOf L) := finite_quotient_of_isOpen_isCompact h0o hLc
  let _ : Fintype (L ⧸ L₀.addSubgroupOf L) := Fintype.ofFinite _
  rw [← fourierProj_apply_act hα_add hα_sm hψ hLo hLc ξ hv₀ w]
  change α v₀ (fourierProjFun α hα_sm ψ hψ L hLo hLc ξ w) =
    fourierProjFun α hα_sm ψ hψ L hLo hLc ξ (α v₀ w)
  rw [fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc h0L h0o h0fix h0ker,
    fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc h0L h0o hfix_v0 h0ker]
  dsimp only [fourierProjAux]
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, ← LinearMap.comp_apply, ← hα_add, add_comm, hα_add, LinearMap.comp_apply]

/-- **Exact Partition-of-Unity Refinement**: for compact open lattices `L₁ ≤ L₂` with
`dualLattice ψ (dualLattice ψ L₁) = L₁`,
`fourierProj L₁ ξ w = ∑_{η ∈ L₁^⊥ / L₂^⊥} fourierProj L₂ (ξ + η) w`. -/
theorem fourierProj_refine {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {α : (Fin d → F) → W →ₗ[ℂ] W}
    (hα_add : ∀ x y, α (x + y) = α x ∘ₗ α y)
    (hα_sm : ∀ w : W, ∃ K : AddSubgroup (Fin d → F),
      IsOpen (K : Set (Fin d → F)) ∧ ∀ v ∈ K, α v w = w)
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {L₁ L₂ : AddSubgroup (Fin d → F)} (hle : L₁ ≤ L₂)
    (hL₁o : IsOpen (L₁ : Set (Fin d → F))) (hL₁c : IsCompact (L₁ : Set (Fin d → F)))
    (hL₂o : IsOpen (L₂ : Set (Fin d → F))) (hL₂c : IsCompact (L₂ : Set (Fin d → F)))
    (hbidual : dualLattice ψ (dualLattice ψ L₁) = L₁)
    [Fintype (dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁))]
    (ξ : Fin d → F) (w : W) :
    fourierProj α hα_add hα_sm ψ hψ L₁ hL₁o hL₁c ξ w =
      ∑ q : dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁),
        fourierProj α hα_add hα_sm ψ hψ L₂ hL₂o hL₂c (ξ + q.out.1) w := by
  classical
  obtain ⟨L₀, h0L₁, h0o, h0fix, h0ker⟩ := exists_fourier_level hα_sm hψ hL₁o ξ w
  have h0L₂ : L₀ ≤ L₂ := h0L₁.trans hle
  have _ : Finite (L₁ ⧸ L₀.addSubgroupOf L₁) := finite_quotient_of_isOpen_isCompact h0o hL₁c
  have _ : Finite (L₂ ⧸ L₀.addSubgroupOf L₂) := finite_quotient_of_isOpen_isCompact h0o hL₂c
  have _ : Finite (L₂ ⧸ L₁.addSubgroupOf L₂) := finite_quotient_of_isOpen_isCompact hL₁o hL₂c
  let _ : Fintype (L₁ ⧸ L₀.addSubgroupOf L₁) := Fintype.ofFinite _
  let _ : Fintype (L₂ ⧸ L₀.addSubgroupOf L₂) := Fintype.ofFinite _
  let _ : Fintype (L₂ ⧸ L₁.addSubgroupOf L₂) := Fintype.ofFinite _
  have hker_shift : ∀ (q : dualLattice ψ L₁ ⧸
      (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁)) (v : Fin d → F),
      v ∈ L₀ → ψ ((ξ + q.out.1) ⬝ᵥ v) = 1 := fun q v hv ↦ by
    rw [add_dotProduct, AddChar.map_add_eq_mul, h0ker v hv, q.out.2 v (h0L₁ hv), mul_one]
  change fourierProjFun α hα_sm ψ hψ L₁ hL₁o hL₁c ξ w =
    ∑ q : dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁),
      fourierProjFun α hα_sm ψ hψ L₂ hL₂o hL₂c (ξ + q.out.1) w
  rw [fourierProjFun_eq_aux hα_add hα_sm hψ hL₁o hL₁c h0L₁ h0o h0fix h0ker]
  have hrhs : ∀ q : dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁),
      fourierProjFun α hα_sm ψ hψ L₂ hL₂o hL₂c (ξ + q.out.1) w =
        fourierProjAux α ψ L₂ L₀ (ξ + q.out.1) w := fun q ↦
    fourierProjFun_eq_aux hα_add hα_sm hψ hL₂o hL₂c h0L₂ h0o h0fix (hker_shift q)
  simp_rw [hrhs]
  dsimp only [fourierProjAux]
  rw [← Finset.smul_sum, Finset.sum_comm]
  obtain ⟨_, horth⟩ := dualLattice_quotient_card_and_orthog hψ hL₁o hL₂c hbidual
  have hinner : ∀ x : L₂ ⧸ L₀.addSubgroupOf L₂,
      ∑ q : dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁),
        ψ (-((ξ + q.out.1) ⬝ᵥ x.out.1)) • α x.out.1 w =
      if x.out.1 ∈ L₁ then
        (Nat.card (L₂ ⧸ L₁.addSubgroupOf L₂) : ℂ) • (ψ (-(ξ ⬝ᵥ x.out.1)) • α x.out.1 w)
      else 0 := fun x ↦ by
    have hfactor :
        ∑ q : dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁),
          ψ (-((ξ + q.out.1) ⬝ᵥ x.out.1)) • α x.out.1 w =
        (∑ q : dualLattice ψ L₁ ⧸ (dualLattice ψ L₂).addSubgroupOf (dualLattice ψ L₁),
          ψ (-(q.out.1 ⬝ᵥ x.out.1))) • (ψ (-(ξ ⬝ᵥ x.out.1)) • α x.out.1 w) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [add_dotProduct, neg_add, AddChar.map_add_eq_mul, smul_smul, mul_comm]
    rw [hfactor]
    by_cases hx : x.out.1 ∈ L₁
    · rw [(horth x.out).1 hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · rw [(horth x.out).2 hx, zero_smul, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  simp_rw [hinner]
  let incl : (L₁ ⧸ L₀.addSubgroupOf L₁) ↪ (L₂ ⧸ L₀.addSubgroupOf L₂) :=
    ⟨QuotientAddGroup.map (L₀.addSubgroupOf L₁) (L₀.addSubgroupOf L₂)
      (AddSubgroup.inclusion hle) (fun _ hx ↦ hx),
     by
       intro a b hab
       obtain ⟨x, rfl⟩ := Quotient.exists_rep a
       obtain ⟨y, rfl⟩ := Quotient.exists_rep b
       change QuotientAddGroup.mk (AddSubgroup.inclusion hle x) =
           QuotientAddGroup.mk (AddSubgroup.inclusion hle y) at hab
       have hm : -x.1 + y.1 ∈ L₀ := by
         simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp hab
       exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr hm)⟩
  have hmem_range : ∀ x : L₂ ⧸ L₀.addSubgroupOf L₂,
      x.out.1 ∈ L₁ ↔ x ∈ Finset.univ.map incl := fun x ↦ by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hx1
      refine ⟨QuotientAddGroup.mk ⟨x.out.1, hx1⟩, ?_⟩
      exact QuotientAddGroup.out_eq' x
    · rintro ⟨a, rfl⟩
      obtain ⟨y, rfl⟩ := Quotient.exists_rep a
      have hm : -(y.1) + (incl (QuotientAddGroup.mk y)).out.1 ∈ L₀ := by
        have h1 : -(incl (QuotientAddGroup.mk y)).out.1 + y.1 ∈ L₀ := by
          simpa [incl, AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp
            (QuotientAddGroup.out_eq' (incl (QuotientAddGroup.mk y)))
        have h2 := L₀.neg_mem h1
        convert h2 using 1; abel
      have hsum_eq : (incl (QuotientAddGroup.mk y)).out.1 =
          y.1 + (-y.1 + (incl (QuotientAddGroup.mk y)).out.1) := by abel
      rw [hsum_eq]
      exact L₁.add_mem y.2 (h0L₁ hm)
  have hsum_filter :
      ∑ x : L₂ ⧸ L₀.addSubgroupOf L₂,
        (if x.out.1 ∈ L₁ then
          (Nat.card (L₂ ⧸ L₁.addSubgroupOf L₂) : ℂ) • (ψ (-(ξ ⬝ᵥ x.out.1)) • α x.out.1 w)
        else 0) =
      (Nat.card (L₂ ⧸ L₁.addSubgroupOf L₂) : ℂ) •
        ∑ a : L₁ ⧸ L₀.addSubgroupOf L₁, ψ (-(ξ ⬝ᵥ a.out.1)) • α a.out.1 w := by
    rw [Finset.smul_sum, ← Finset.sum_filter]
    have hfil : Finset.univ.filter (fun x : L₂ ⧸ L₀.addSubgroupOf L₂ ↦ x.out.1 ∈ L₁) =
        Finset.univ.map incl := by
      ext x; simp [hmem_range]
    rw [hfil, Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    have heq : (QuotientAddGroup.mk (incl a).out : L₂ ⧸ L₀.addSubgroupOf L₂) =
        QuotientAddGroup.mk ⟨a.out.1, hle a.out.2⟩ := by
      rw [QuotientAddGroup.out_eq']
      change incl a = incl (QuotientAddGroup.mk a.out)
      rw [QuotientAddGroup.out_eq']
    exact fourierProjAux_term_eq hα_add h0fix h0ker heq
  have htower : Fintype.card (L₂ ⧸ L₀.addSubgroupOf L₂) =
      Nat.card (L₂ ⧸ L₁.addSubgroupOf L₂) * Fintype.card (L₁ ⧸ L₀.addSubgroupOf L₁) := by
    let proj : (L₂ ⧸ L₀.addSubgroupOf L₂) → (L₂ ⧸ L₁.addSubgroupOf L₂) :=
      QuotientAddGroup.map (L₀.addSubgroupOf L₂) (L₁.addSubgroupOf L₂) (AddMonoidHom.id L₂)
        (fun _ hx ↦ h0L₁ hx)
    have hfib : ∀ q₀ : L₂ ⧸ L₁.addSubgroupOf L₂,
        (Finset.univ.filter fun q₁ ↦ proj q₁ = q₀).card =
          Fintype.card (L₁ ⧸ L₀.addSubgroupOf L₁) :=
      quotient_tower_fiber_card h0L₁ hle
    have h1 : Fintype.card (L₂ ⧸ L₀.addSubgroupOf L₂) =
        ∑ q₀ : L₂ ⧸ L₁.addSubgroupOf L₂, (Finset.univ.filter fun q₁ ↦ proj q₁ = q₀).card := by
      rw [← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
    rw [h1, Nat.card_eq_fintype_card]; simp [hfib]
  rw [hsum_filter, smul_smul, htower, Nat.cast_mul, mul_inv]
  have hne : (Nat.card (L₂ ⧸ L₁.addSubgroupOf L₂) : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
  rw [mul_comm ((Nat.card (L₂ ⧸ L₁.addSubgroupOf L₂) : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hne,
    mul_one]

/-- **`GL_d(F)`-covariance of `fourierProj`**: if `U : W ≃ₗ[ℂ] W` intertwines `α` via
`U (α v w) = α (g.val.mulVec v) (U w)`, then
`U (fourierProj L ξ w) = fourierProj (mapLattice g L) (ξ ᵥ* g⁻¹.val) (U w)`. -/
theorem fourierProj_gl_conj {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {α : (Fin d → F) → W →ₗ[ℂ] W}
    (hα_add : ∀ x y, α (x + y) = α x ∘ₗ α y)
    (hα_sm : ∀ w : W, ∃ K : AddSubgroup (Fin d → F),
      IsOpen (K : Set (Fin d → F)) ∧ ∀ v ∈ K, α v w = w)
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {L : AddSubgroup (Fin d → F)} (hLo : IsOpen (L : Set (Fin d → F)))
    (hLc : IsCompact (L : Set (Fin d → F)))
    (g : GL (Fin d) F) (U : W ≃ₗ[ℂ] W)
    (hU : ∀ (v : Fin d → F) (w : W), U (α v w) = α (g.val.mulVec v) (U w))
    (ξ : Fin d → F) (w : W) :
    U (fourierProj α hα_add hα_sm ψ hψ L hLo hLc ξ w) =
      fourierProj α hα_add hα_sm ψ hψ (mapLattice g L)
        (isOpen_mapLattice g hLo) (isCompact_mapLattice g hLc) (ξ ᵥ* g⁻¹.val) (U w) := by
  classical
  obtain ⟨L₀, h0L, h0o, h0fix, h0ker⟩ := exists_fourier_level hα_sm hψ hLo ξ w
  let M := mapLattice g L
  let M₀ := mapLattice g L₀
  have hM₀_le : M₀ ≤ M := by
    intro x hx; rw [mem_mapLattice_iff] at hx ⊢; exact h0L hx
  have hM₀o : IsOpen (M₀ : Set (Fin d → F)) := isOpen_mapLattice g h0o
  have hM₀fix : ∀ v ∈ M₀, α v (U w) = U w := by
    intro v hv
    rw [mem_mapLattice_iff] at hv
    have h1 := hU (g⁻¹.val.mulVec v) w
    rw [Matrix.mulVec_mulVec, gl_mul_inv_val, Matrix.one_mulVec, h0fix _ hv] at h1
    exact h1.symm
  have hM₀ker : ∀ v ∈ M₀, ψ ((ξ ᵥ* g⁻¹.val) ⬝ᵥ v) = 1 := by
    intro v hv
    rw [mem_mapLattice_iff] at hv
    rw [← Matrix.dotProduct_mulVec]
    exact h0ker _ hv
  have _ : Finite (L ⧸ L₀.addSubgroupOf L) := finite_quotient_of_isOpen_isCompact h0o hLc
  have _ : Finite (M ⧸ M₀.addSubgroupOf M) :=
    finite_quotient_of_isOpen_isCompact hM₀o (isCompact_mapLattice g hLc)
  let _ : Fintype (L ⧸ L₀.addSubgroupOf L) := Fintype.ofFinite _
  let _ : Fintype (M ⧸ M₀.addSubgroupOf M) := Fintype.ofFinite _
  change U (fourierProjFun α hα_sm ψ hψ L hLo hLc ξ w) =
    fourierProjFun α hα_sm ψ hψ M (isOpen_mapLattice g hLo) (isCompact_mapLattice g hLc)
      (ξ ᵥ* g⁻¹.val) (U w)
  rw [fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc h0L h0o h0fix h0ker,
    fourierProjFun_eq_aux hα_add hα_sm hψ (isOpen_mapLattice g hLo) (isCompact_mapLattice g hLc)
      hM₀_le hM₀o hM₀fix hM₀ker]
  let e : (L ⧸ L₀.addSubgroupOf L) ≃ (M ⧸ M₀.addSubgroupOf M) :=
    { toFun q := QuotientAddGroup.mk ⟨g.val.mulVec q.out.1, ⟨q.out.1, q.out.2, rfl⟩⟩
      invFun r := QuotientAddGroup.mk ⟨g⁻¹.val.mulVec r.out.1,
        (mem_mapLattice_iff (g := g) (L := L)).mp r.out.2⟩
      left_inv q := by
        conv_rhs => rw [← QuotientAddGroup.out_eq' q]
        refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr ?_)
        have h1 : -(QuotientAddGroup.mk ⟨g.val.mulVec q.out.1, ⟨q.out.1, q.out.2, rfl⟩⟩ :
            M ⧸ M₀.addSubgroupOf M).out.1 + g.val.mulVec q.out.1 ∈ M₀ := by
          simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp
            (QuotientAddGroup.out_eq'
              (QuotientAddGroup.mk ⟨g.val.mulVec q.out.1, ⟨q.out.1, q.out.2, rfl⟩⟩ :
                M ⧸ M₀.addSubgroupOf M))
        rw [mem_mapLattice_iff, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          gl_inv_mul_val, Matrix.one_mulVec] at h1
        exact h1
      right_inv r := by
        conv_rhs => rw [← QuotientAddGroup.out_eq' r]
        refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr ?_)
        have h1 : -(QuotientAddGroup.mk ⟨g⁻¹.val.mulVec r.out.1,
              (mem_mapLattice_iff (g := g) (L := L)).mp r.out.2⟩ :
              L ⧸ L₀.addSubgroupOf L).out.1 + g⁻¹.val.mulVec r.out.1 ∈ L₀ := by
          simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp
            (QuotientAddGroup.out_eq'
              (QuotientAddGroup.mk ⟨g⁻¹.val.mulVec r.out.1,
                (mem_mapLattice_iff (g := g) (L := L)).mp r.out.2⟩ :
                L ⧸ L₀.addSubgroupOf L))
        have hm' : g.val.mulVec (-(QuotientAddGroup.mk ⟨g⁻¹.val.mulVec r.out.1,
              (mem_mapLattice_iff (g := g) (L := L)).mp r.out.2⟩ :
              L ⧸ L₀.addSubgroupOf L).out.1 + g⁻¹.val.mulVec r.out.1) ∈ M₀ := ⟨_, h1, rfl⟩
        rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, gl_mul_inv_val,
          Matrix.one_mulVec] at hm'
        exact hm' }
  dsimp only [fourierProjAux]
  rw [map_smul, map_sum, Fintype.card_congr e]
  congr 1
  refine Fintype.sum_equiv e _ _ fun q ↦ ?_
  rw [map_smul, hU]
  have heq : (QuotientAddGroup.mk ⟨g.val.mulVec q.out.1, ⟨q.out.1, q.out.2, rfl⟩⟩ :
      M ⧸ M₀.addSubgroupOf M) = QuotientAddGroup.mk (e q).out :=
    (QuotientAddGroup.out_eq' (e q)).symm
  have hterm := fourierProjAux_term_eq (α := α) (ψ := ψ) (L := M) (L₀ := M₀)
    (ξ := ξ ᵥ* g⁻¹.val) (w := U w) hα_add hM₀fix hM₀ker heq
  rw [← hterm]
  congr 2
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, gl_inv_mul_val, Matrix.one_mulVec]

/-- Action of a `(F^d, ψ_{ξ₀})`-twisted functional `ℓ` on `fourierProj L ξ w` when
`ξ - ξ₀ ∈ dualLattice ψ L`: `ℓ (fourierProj L ξ w) = ℓ w`. -/
theorem functional_apply_fourierProj_of_mem {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {α : (Fin d → F) → W →ₗ[ℂ] W}
    (hα_add : ∀ x y, α (x + y) = α x ∘ₗ α y)
    (hα_sm : ∀ w : W, ∃ K : AddSubgroup (Fin d → F),
      IsOpen (K : Set (Fin d → F)) ∧ ∀ v ∈ K, α v w = w)
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {L : AddSubgroup (Fin d → F)} (hLo : IsOpen (L : Set (Fin d → F)))
    (hLc : IsCompact (L : Set (Fin d → F)))
    {ξ₀ : Fin d → F} (ℓ : W →ₗ[ℂ] ℂ)
    (hℓ : ∀ (v : Fin d → F) (w : W), ℓ (α v w) = ψ (ξ₀ ⬝ᵥ v) * ℓ w)
    {ξ : Fin d → F} (hmem : ξ - ξ₀ ∈ dualLattice ψ L) (w : W) :
    ℓ (fourierProj α hα_add hα_sm ψ hψ L hLo hLc ξ w) = ℓ w := by
  classical
  obtain ⟨L₀, h0L, h0o, h0fix, h0ker⟩ := exists_fourier_level hα_sm hψ hLo ξ w
  have _ : Finite (L ⧸ L₀.addSubgroupOf L) := finite_quotient_of_isOpen_isCompact h0o hLc
  let _ : Fintype (L ⧸ L₀.addSubgroupOf L) := Fintype.ofFinite _
  change ℓ (fourierProjFun α hα_sm ψ hψ L hLo hLc ξ w) = ℓ w
  rw [fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc h0L h0o h0fix h0ker]
  dsimp only [fourierProjAux]
  rw [map_smul, map_sum, smul_eq_mul]
  have hsum : ∑ q : L ⧸ L₀.addSubgroupOf L, ℓ (ψ (-(ξ ⬝ᵥ q.out.1)) • α q.out.1 w) =
      (∑ q : L ⧸ L₀.addSubgroupOf L, ψ (-((ξ - ξ₀) ⬝ᵥ q.out.1))) * ℓ w := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, smul_eq_mul, hℓ q.out.1 w, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; rw [sub_dotProduct]; ring
  rw [hsum]
  have hconst : ∀ q : L ⧸ L₀.addSubgroupOf L, ψ (-((ξ - ξ₀) ⬝ᵥ q.out.1)) = 1 := fun q ↦ by
    have h1 := hmem q.out.1 q.out.2
    have h2 : ψ (-((ξ - ξ₀) ⬝ᵥ q.out.1)) * ψ ((ξ - ξ₀) ⬝ᵥ q.out.1) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    rwa [h1, mul_one] at h2
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hne : (Fintype.card (L ⧸ L₀.addSubgroupOf L) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Action of a `(F^d, ψ_{ξ₀})`-twisted functional `ℓ` on `fourierProj L ξ w` when
`ξ - ξ₀ ∉ dualLattice ψ L`: `ℓ (fourierProj L ξ w) = 0`. -/
theorem functional_apply_fourierProj_of_notMem {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {α : (Fin d → F) → W →ₗ[ℂ] W}
    (hα_add : ∀ x y, α (x + y) = α x ∘ₗ α y)
    (hα_sm : ∀ w : W, ∃ K : AddSubgroup (Fin d → F),
      IsOpen (K : Set (Fin d → F)) ∧ ∀ v ∈ K, α v w = w)
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {L : AddSubgroup (Fin d → F)} (hLo : IsOpen (L : Set (Fin d → F)))
    (hLc : IsCompact (L : Set (Fin d → F)))
    {ξ₀ : Fin d → F} (ℓ : W →ₗ[ℂ] ℂ)
    (hℓ : ∀ (v : Fin d → F) (w : W), ℓ (α v w) = ψ (ξ₀ ⬝ᵥ v) * ℓ w)
    {ξ : Fin d → F} (hmem : ξ - ξ₀ ∉ dualLattice ψ L) (w : W) :
    ℓ (fourierProj α hα_add hα_sm ψ hψ L hLo hLc ξ w) = 0 := by
  classical
  obtain ⟨L₀, h0L, h0o, h0fix, h0ker⟩ := exists_fourier_level hα_sm hψ hLo ξ w
  have _ : Finite (L ⧸ L₀.addSubgroupOf L) := finite_quotient_of_isOpen_isCompact h0o hLc
  let _ : Fintype (L ⧸ L₀.addSubgroupOf L) := Fintype.ofFinite _
  change ℓ (fourierProjFun α hα_sm ψ hψ L hLo hLc ξ w) = 0
  rw [fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc h0L h0o h0fix h0ker]
  dsimp only [fourierProjAux]
  rw [map_smul, map_sum, smul_eq_mul]
  have hsum : ∑ q : L ⧸ L₀.addSubgroupOf L, ℓ (ψ (-(ξ ⬝ᵥ q.out.1)) • α q.out.1 w) =
      (∑ q : L ⧸ L₀.addSubgroupOf L, ψ (-((ξ - ξ₀) ⬝ᵥ q.out.1))) * ℓ w := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, smul_eq_mul, hℓ q.out.1 w, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; rw [sub_dotProduct]; ring
  rw [hsum]
  have hnot : ¬ ∀ v ∈ L, ψ ((ξ - ξ₀) ⬝ᵥ v) = 1 := hmem
  push Not at hnot
  obtain ⟨v₀, hv₀L, hv₀_ne⟩ := hnot
  have hneg_ne : ψ (-((ξ - ξ₀) ⬝ᵥ v₀)) ≠ 1 := fun h1 ↦ by
    have h2 : ψ (-((ξ - ξ₀) ⬝ᵥ v₀)) * ψ ((ξ - ξ₀) ⬝ᵥ v₀) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    rw [h1, one_mul] at h2; exact hv₀_ne h2
  by_cases hℓw : ℓ w = 0
  · simp [hℓw]
  · have h0ker_diff : ∀ v ∈ L₀, ψ ((ξ - ξ₀) ⬝ᵥ v) = 1 := fun v hv ↦ by
      have h1 : ℓ (α v w) = ℓ w := congrArg ℓ (h0fix v hv)
      rw [hℓ v w] at h1
      have hξ₀v : ψ (ξ₀ ⬝ᵥ v) = 1 := mul_right_cancel₀ hℓw (by simpa using h1)
      have hneg : ψ (-(ξ₀ ⬝ᵥ v)) = 1 := by
        have hb : ψ (-(ξ₀ ⬝ᵥ v)) * ψ (ξ₀ ⬝ᵥ v) = 1 := by
          rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
        rwa [hξ₀v, mul_one] at hb
      rw [sub_dotProduct, sub_eq_add_neg, AddChar.map_add_eq_mul, h0ker v hv, hneg, mul_one]
    have hshift : ψ (-((ξ - ξ₀) ⬝ᵥ v₀)) *
        (∑ q : L ⧸ L₀.addSubgroupOf L, ψ (-((ξ - ξ₀) ⬝ᵥ q.out.1))) =
        ∑ q : L ⧸ L₀.addSubgroupOf L, ψ (-((ξ - ξ₀) ⬝ᵥ q.out.1)) := by
      rw [Finset.mul_sum]
      let s : L ⧸ L₀.addSubgroupOf L := QuotientAddGroup.mk ⟨v₀, hv₀L⟩
      refine Fintype.sum_equiv (Equiv.addLeft s) _ _ fun q ↦ ?_
      change ψ (-((ξ - ξ₀) ⬝ᵥ v₀)) * ψ (-((ξ - ξ₀) ⬝ᵥ q.out.1)) =
        ψ (-((ξ - ξ₀) ⬝ᵥ (s + q).out.1))
      have hmem_d : -(v₀ + q.out.1) + (s + q).out.1 ∈ L₀ := by
        have hq : (QuotientAddGroup.mk (⟨v₀, hv₀L⟩ + q.out) : L ⧸ L₀.addSubgroupOf L) =
            QuotientAddGroup.mk (s + q).out := by
          rw [QuotientAddGroup.out_eq']
          change s + QuotientAddGroup.mk q.out = s + q
          rw [QuotientAddGroup.out_eq']
        simpa [AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.mp hq
      have heq_v : (s + q).out.1 = (v₀ + q.out.1) + (-(v₀ + q.out.1) + (s + q).out.1) := by abel
      rw [heq_v, dotProduct_add, neg_add, AddChar.map_add_eq_mul]
      have hkill : ψ (-((ξ - ξ₀) ⬝ᵥ (-(v₀ + q.out.1) + (s + q).out.1))) = 1 := by
        have ha := h0ker_diff _ hmem_d
        have hb : ψ (-((ξ - ξ₀) ⬝ᵥ (-(v₀ + q.out.1) + (s + q).out.1))) *
            ψ ((ξ - ξ₀) ⬝ᵥ (-(v₀ + q.out.1) + (s + q).out.1)) = 1 := by
          rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
        rwa [ha, mul_one] at hb
      rw [hkill, mul_one, dotProduct_add, neg_add, AddChar.map_add_eq_mul]
    have hzero : ∑ q : L ⧸ L₀.addSubgroupOf L, ψ (-((ξ - ξ₀) ⬝ᵥ q.out.1)) = 0 :=
      (mul_eq_zero.mp (by linear_combination hshift)).resolve_left (sub_ne_zero.mpr hneg_ne)
    rw [hzero, zero_mul, mul_zero]

/-- Frequency congruence for `fourierProj`: if `ξ₁ - ξ₂ ∈ dualLattice ψ L`, then
`fourierProj L ξ₁ w = fourierProj L ξ₂ w`. -/
theorem fourierProj_congr_freq {d : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {α : (Fin d → F) → W →ₗ[ℂ] W}
    (hα_add : ∀ x y, α (x + y) = α x ∘ₗ α y)
    (hα_sm : ∀ w : W, ∃ K : AddSubgroup (Fin d → F),
      IsOpen (K : Set (Fin d → F)) ∧ ∀ v ∈ K, α v w = w)
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {L : AddSubgroup (Fin d → F)} (hLo : IsOpen (L : Set (Fin d → F)))
    (hLc : IsCompact (L : Set (Fin d → F)))
    {ξ₁ ξ₂ : Fin d → F} (hdiff : ξ₁ - ξ₂ ∈ dualLattice ψ L) (w : W) :
    fourierProj α hα_add hα_sm ψ hψ L hLo hLc ξ₁ w =
      fourierProj α hα_add hα_sm ψ hψ L hLo hLc ξ₂ w := by
  classical
  obtain ⟨L₁, h1L, h1o, h1fix, h1ker⟩ := exists_fourier_level hα_sm hψ hLo ξ₁ w
  obtain ⟨L₂, h2L, h2o, h2fix, h2ker⟩ := exists_fourier_level hα_sm hψ hLo ξ₂ w
  let L₀ : AddSubgroup (Fin d → F) := L₁ ⊓ L₂
  have h0L : L₀ ≤ L := inf_le_left.trans h1L
  have h0o : IsOpen (L₀ : Set (Fin d → F)) := h1o.inter h2o
  have _ : Finite (L ⧸ L₀.addSubgroupOf L) := finite_quotient_of_isOpen_isCompact h0o hLc
  let _ : Fintype (L ⧸ L₀.addSubgroupOf L) := Fintype.ofFinite _
  change fourierProjFun α hα_sm ψ hψ L hLo hLc ξ₁ w =
    fourierProjFun α hα_sm ψ hψ L hLo hLc ξ₂ w
  rw [fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc h0L h0o
        (fun v hv ↦ h1fix v hv.1) (fun v hv ↦ h1ker v hv.1),
    fourierProjFun_eq_aux hα_add hα_sm hψ hLo hLc h0L h0o
        (fun v hv ↦ h2fix v hv.2) (fun v hv ↦ h2ker v hv.2)]
  dsimp only [fourierProjAux]
  refine congrArg (fun x : W ↦ ((Fintype.card (L ⧸ L₀.addSubgroupOf L) : ℂ)⁻¹) • x) ?_
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  have h1 : ψ ((ξ₁ - ξ₂) ⬝ᵥ q.out.1) = 1 := hdiff q.out.1 q.out.2
  have hneg : ψ (-((ξ₁ - ξ₂) ⬝ᵥ q.out.1)) = 1 := by
    have hb : ψ (-((ξ₁ - ξ₂) ⬝ᵥ q.out.1)) * ψ ((ξ₁ - ξ₂) ⬝ᵥ q.out.1) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    rwa [h1, mul_one] at hb
  have heq : -(ξ₁ ⬝ᵥ q.out.1) = -(ξ₂ ⬝ᵥ q.out.1) + -((ξ₁ - ξ₂) ⬝ᵥ q.out.1) := by
    rw [sub_dotProduct]; ring
  rw [heq, AddChar.map_add_eq_mul, hneg, mul_one]

end FourierProjections

end PadicReductive

end PaperLib
