module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Brauer Virtual-Character Descent and Solvable CM Patching
Finite-group character induction, Brauer virtual-character decompositions, virtual norm-one
irreducibility, and solvable CM Frobenius trace patching over concrete Mathlib structures:
1. Mackey-Brauer induced class functions and Frobenius reciprocity (`inducedChar`, `charInner`,
   `inducedChar_mul_res`, `frobenius_reciprocity`).
2. Brauer virtual charts and rank-2 non-abelian realizations on `Equiv.Perm (Fin 3)` and
   `DihedralGroup 4` (`BrauerChart`, `brauer_trace_recovery`, `s3BrauerChart`, `d4BrauerChart`).
3. Virtual norm-one irreducibility (`virtual_norm_one_irrep`, `s3Irrep`, `sharpness_neg_degree`).
4. Solvable CM patching and Frobenius polynomial uniqueness (`frobPoly`, `det_fin2_eq_trace_sq`,
   `brauer_cm_descent_patch`, `biquadratic_cm_patching`, `sharpness_two_quad_cm`).
## References
* G. Chenevier and M. Harris (2013), *Construction of automorphic Galois representations, II*,
  Cambridge J. Math. 1, 53-73.
* J. Arthur and L. Clozel (1989), *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Annals of Mathematics Studies 120, Princeton University Press.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.BrauerVirtualDescent

/-! ### 1. Mackey-Brauer Induced Class Functions and Frobenius Reciprocity -/
/-- Predicate stating that `χ : G → K` is invariant under conjugation in `G`. -/
def IsClassFun (G K : Type*) [Group G] (χ : G → K) : Prop := ∀ x g : G, χ (x * g * x⁻¹) = χ g
/-- Every constant function on a group `G` is a class function. -/
@[scoped simp] theorem isClassFun_const {G K : Type*} [Group G] (c : K) :
    IsClassFun G K (fun _ ↦ c) := fun _ _ ↦ rfl
/-- The unit-valued trivial character `g ↦ 1` on a group `G`. -/
def trivialChar (G K : Type*) [One K] : G → K := fun _ ↦ 1
private theorem isClassFun_add {G K : Type*} [Group G] [Add K] {χ₁ χ₂ : G → K} (h₁ : IsClassFun G K
    χ₁) (h₂ : IsClassFun G K χ₂) : IsClassFun G K (fun g ↦ χ₁ g + χ₂ g) :=
  fun x g ↦ congrArg₂ (· + ·) (h₁ x g) (h₂ x g)
private theorem isClassFun_sub {G K : Type*} [Group G] [Sub K] {χ₁ χ₂ : G → K} (h₁ : IsClassFun G K
    χ₁) (h₂ : IsClassFun G K χ₂) : IsClassFun G K (fun g ↦ χ₁ g - χ₂ g) :=
  fun x g ↦ congrArg₂ (· - ·) (h₁ x g) (h₂ x g)
private theorem isClassFun_smul {G K : Type*} [Group G] [Mul K] (c : K) {χ : G → K} (hχ :
    IsClassFun G K χ) : IsClassFun G K (fun g ↦ c * χ g) :=
  fun x g ↦ congrArg (c * ·) (hχ x g)
private theorem isClassFun_sum {G K ι : Type*} [Group G] [AddCommMonoid K] (s : Finset ι) {f : ι →
    G → K} (hf : ∀ i ∈ s, IsClassFun G K (f i)) : IsClassFun G K (fun g ↦ ∑ i ∈ s, f i g) :=
  fun x g ↦ Finset.sum_congr rfl fun i hi ↦ hf i hi x g
/-- Restriction of a function `χ : G → K` to a subgroup `H ≤ G`. -/
def resChar {G K : Type*} [Group G] (H : Subgroup G) (χ : G → K) : H → K := fun h ↦ χ h.1
/-- Pointwise evaluation of `resChar H χ`. -/
@[scoped simp] theorem resChar_apply {G K : Type*} [Group G] (H : Subgroup G) (χ : G → K) (h : H) :
    resChar H χ h = χ h.1 := rfl
/-- Character `g ↦ tr(ρ(g))` of a matrix representation `ρ : G →* GL_n(K)`. -/
def repChar {G K : Type*} [Group G] [Field K] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) : G → K := fun g ↦ Matrix.trace (ρ g).1
/-- Pointwise evaluation of `repChar ρ`. -/
@[scoped simp] theorem repChar_apply {G K : Type*} [Group G] [Field K] {n : ℕ} (ρ : G →*
    Matrix.GeneralLinearGroup (Fin n) K) (g : G) : repChar ρ g = Matrix.trace (ρ g).1 := rfl
/-- At `1 ∈ G`, `repChar ρ 1` equals the rank `(n : K)`. -/
@[scoped simp] theorem repChar_one {G K : Type*} [Group G] [Field K] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) : repChar ρ 1 = (n : K) := by simp [repChar]
/-- The matrix trace character `repChar ρ` of any `GL_n(K)` representation is a class function. -/
theorem isClassFun_repChar {G K : Type*} [Group G] [Field K] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) : IsClassFun G K (repChar ρ) := fun x g ↦ by
  simp only [repChar, map_mul, Units.val_mul]
  rw [Matrix.trace_mul_comm ((ρ x).1 * (ρ g).1) (ρ x⁻¹).1, ← Matrix.mul_assoc]
  have hinv : (ρ x⁻¹).1 * (ρ x).1 = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  rw [hinv, Matrix.one_mul]
/-- Conjugating a matrix representation `ρ` by `P ∈ GL_n(K)` preserves its character. -/
theorem repChar_conj_eq {G K : Type*} [Group G] [Field K] {n : ℕ} (ρ : G →*
    Matrix.GeneralLinearGroup (Fin n) K) (P : Matrix.GeneralLinearGroup (Fin n) K) (g : G) :
    Matrix.trace (P.1 * (ρ g).1 * P⁻¹.1) = repChar ρ g := by
  rw [Matrix.trace_mul_comm (P.1 * (ρ g).1) P⁻¹.1, ← Matrix.mul_assoc]
  have hP : P⁻¹.1 * P.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hP, Matrix.one_mul, repChar_apply]
/-- Mackey-Brauer induced class function `(Ind_H^G ψ)(g)` normalized by `(Fintype.card H : K)⁻¹`. -/
noncomputable def inducedChar {G K : Type*} [Group G] [Fintype G] [Field K]
    [CharZero K] (H : Subgroup G) (ψ : H → K) (g : G) : K := by
  classical
  exact (Rat.castHom K (Fintype.card H : ℚ))⁻¹ *
    ∑ x : G, if h : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, h⟩ else 0
/-- For every subgroup `H ≤ G` and `ψ : H → K`, `inducedChar H ψ` is a class function. -/
theorem isClassFun_induced {G K : Type*} [Group G] [Fintype G] [Field K] [CharZero
    K] (H : Subgroup G) (ψ : H → K) : IsClassFun G K (inducedChar H ψ) := by
  classical
  intro y g
  unfold inducedChar
  rw [← Equiv.sum_comp (Equiv.mulRight y⁻¹)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  have hmul : (x * y⁻¹) * (y * g * y⁻¹) * (x * y⁻¹)⁻¹ = x * g * x⁻¹ := by group
  change (if h : (x * y⁻¹) * (y * g * y⁻¹) * (x * y⁻¹)⁻¹ ∈ H then ψ ⟨_, h⟩ else 0) = _
  by_cases hx : x * g * x⁻¹ ∈ H
  · have hxy : (x * y⁻¹) * (y * g * y⁻¹) * (x * y⁻¹)⁻¹ ∈ H := hmul.symm ▸ hx
    simp only [hxy, hx, ↓reduceDIte]
    exact congrArg ψ (Subtype.ext hmul)
  · have hxy : (x * y⁻¹) * (y * g * y⁻¹) * (x * y⁻¹)⁻¹ ∉ H := fun h ↦ hx (hmul ▸ h)
    simp only [hxy, hx, ↓reduceDIte]
private theorem card_group_eq_mul_index {G K : Type*} [Group G] [Fintype G] [Field K] (H : Subgroup
    G) [Fintype H] : (Fintype.card G : K) = (Fintype.card H : K) * (H.index : K) := by
  have hc := Subgroup.card_mul_index H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  rw [← hc, Nat.cast_mul]
/-- Evaluating `inducedChar H ψ` at `1 ∈ G` multiplies `ψ 1` by `[G : H]`. -/
theorem inducedChar_one {G K : Type*} [Group G] [Fintype G] [Field K] [CharZero K]
    (H : Subgroup G) (ψ : H → K) : inducedChar H ψ 1 = (H.index : K) * ψ 1 := by
  classical
  unfold inducedChar
  have hmem : ∀ x : G, x * 1 * x⁻¹ = 1 := fun _ ↦ by group
  have hterm : ∀ x : G, (if h : x * 1 * x⁻¹ ∈ H then ψ ⟨x * 1 * x⁻¹, h⟩ else 0) = ψ 1 := fun x ↦ by
    have hx : x * 1 * x⁻¹ ∈ H := (hmem x).symm ▸ H.one_mem
    simp only [hx, ↓reduceDIte]
    exact congrArg ψ (Subtype.ext (hmem x))
  simp_rw [map_natCast, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_group_eq_mul_index H]
  have hcardH : (Fintype.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcardH]
private theorem inducedChar_bot_ne {G K : Type*} [Group G] [Fintype G] [Field K]
    [CharZero K] (ψ : (⊥ : Subgroup G) → K) {g : G} (hg : g ≠ 1) : inducedChar (⊥ : Subgroup G) ψ g
    = 0 := by
  classical
  unfold inducedChar
  have hnot : ∀ x : G, x * g * x⁻¹ ∉ (⊥ : Subgroup G) := fun x hmem ↦ hg (calc
    g = x⁻¹ * (x * g * x⁻¹) * x := by group
    _ = x⁻¹ * 1 * x := by rw [Subgroup.mem_bot.mp hmem]
    _ = 1 := by group)
  rw [Finset.sum_eq_zero fun x _ ↦ by simp [hnot x], mul_zero]
private theorem inducedChar_normal_not_mem {G K : Type*} [Group G] [Fintype G]
    [Field K] [CharZero K] (N : Subgroup G) [hN : N.Normal] (ψ : N → K) {g : G} (hg : g ∉ N) :
    inducedChar N ψ g = 0 := by
  classical
  unfold inducedChar
  have hnot : ∀ x : G, x * g * x⁻¹ ∉ N := fun x hx ↦
    hg ((by group : x⁻¹ * (x * g * x⁻¹) * (x⁻¹)⁻¹ = g) ▸ hN.conj_mem _ hx x⁻¹)
  rw [Finset.sum_eq_zero fun x _ ↦ by simp [hnot x], mul_zero]
private theorem inducedChar_normal_const {G K : Type*} [Group G] [Fintype G] [Field
    K] [CharZero K] (N : Subgroup G) [hN : N.Normal] (c : K) {g : G} (hg : g ∈ N) : inducedChar N
    (fun _ ↦ c) g = (N.index : K) * c := by
  classical
  unfold inducedChar
  have hterm : ∀ x : G, (if _ : x * g * x⁻¹ ∈ N then c else 0) = c :=
    fun x ↦ by simp [hN.conj_mem g hg x]
  simp_rw [map_natCast, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_group_eq_mul_index N]
  have hcardN : (Fintype.card N : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcardN]
private theorem inducedChar_add {G K : Type*} [Group G] [Fintype G] [Field K]
    [CharZero K] (H : Subgroup G) (ψ₁ ψ₂ : H → K) (g : G) : inducedChar H (fun h ↦ ψ₁ h + ψ₂ h) g =
    inducedChar H ψ₁ g + inducedChar H ψ₂ g := by
  classical
  unfold inducedChar
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  by_cases hx : x * g * x⁻¹ ∈ H
  · simp [hx]
  · simp [hx]
/-- Brauer projection formula: `Ind_H^G(χ|_H · ψ) = χ · Ind_H^G(ψ)` for any class function `χ`. -/
theorem inducedChar_mul_res {G K : Type*} [Group G] [Fintype G] [Field K] [CharZero
    K] (H : Subgroup G) {χ : G → K} (hχ : IsClassFun G K χ) (ψ : H → K) (g : G) : inducedChar H
    (fun h ↦ χ h.1 * ψ h) g = χ g * inducedChar H ψ g := by
  classical
  unfold inducedChar
  have hsum : (∑ x : G, if h : x * g * x⁻¹ ∈ H
      then χ (x * g * x⁻¹) * ψ ⟨x * g * x⁻¹, h⟩ else 0) =
      χ g * ∑ x : G, if h : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, h⟩ else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_dite, mul_zero, ← hχ x g]
  rw [map_natCast]
  change (Fintype.card H : K)⁻¹ * (∑ x : G, if h : x * g * x⁻¹ ∈ H
      then χ (x * g * x⁻¹) * ψ ⟨x * g * x⁻¹, h⟩ else 0) = _
  rw [hsum]
  ring
/-- Normalized bilinear character pairing `|G|⁻¹ ∑_{g ∈ G} χ₁(g⁻¹) χ₂(g)` on a finite group. -/
noncomputable def charInner (G : Type*) {K : Type*} [Group G] [Fintype G] [Field K] [CharZero K]
    (χ₁ χ₂ : G → K) : K :=
  (Rat.castHom K (Fintype.card G : ℚ))⁻¹ * ∑ g : G, χ₁ g⁻¹ * χ₂ g
private theorem charInner_sum_left (G : Type*) {K ι : Type*} [Group G] [Fintype G] [Field K]
    [CharZero K] (s : Finset ι) (f : ι → G → K) (ψ : G → K) : charInner G (fun g ↦ ∑ i ∈ s, f i g)
    ψ = ∑ i ∈ s, charInner G (f i) ψ := by
  unfold charInner
  have hs : (∑ g : G, (∑ i ∈ s, f i g⁻¹) * ψ g) = ∑ i ∈ s, ∑ g : G, f i g⁻¹ * ψ g := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [map_natCast]
  change (Fintype.card G : K)⁻¹ * (∑ g : G, (∑ i ∈ s, f i g⁻¹) * ψ g) = _
  rw [hs, Finset.mul_sum]
private theorem charInner_sum_right (G : Type*) {K ι : Type*} [Group G] [Fintype G] [Field K]
    [CharZero K] (χ : G → K) (s : Finset ι) (f : ι → G → K) : charInner G χ (fun g ↦ ∑ i ∈ s, f i
    g) = ∑ i ∈ s, charInner G χ (f i) := by
  unfold charInner
  have hs : (∑ g : G, χ g⁻¹ * ∑ i ∈ s, f i g) = ∑ i ∈ s, ∑ g : G, χ g⁻¹ * f i g := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [map_natCast]
  change (Fintype.card G : K)⁻¹ * (∑ g : G, χ g⁻¹ * ∑ i ∈ s, f i g) = _
  rw [hs, Finset.mul_sum]
/-- Exact Frobenius reciprocity: `⟨χ, Ind_H^G ψ⟩_G = ⟨χ|_H, ψ⟩_H` for any class function `χ`. -/
theorem frobenius_reciprocity {G K : Type*} [Group G] [Fintype G] [Field K]
    [CharZero K] {H : Subgroup G} [Fintype H] {χ : G → K} (hχ : IsClassFun G K χ) (ψ : H → K) :
    charInner G χ (inducedChar H ψ) = charInner H (resChar H χ) ψ := by
  classical
  unfold charInner inducedChar resChar
  simp only [map_natCast]
  have hcardG : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hswap : ∀ cH : K,
      (∑ g : G, χ g⁻¹ * (cH * ∑ x : G, if h : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, h⟩ else 0)) =
        cH * ∑ x : G, ∑ g : G, if h : x * g * x⁻¹ ∈ H then χ g⁻¹ * ψ ⟨x * g * x⁻¹, h⟩ else 0 :=
    fun cH ↦ by
      rw [← Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← mul_assoc, mul_comm (χ g⁻¹) cH, mul_assoc, Finset.mul_sum]
      exact congrArg (cH * ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_dite, mul_zero])
  rw [hswap]
  have hinner : ∀ x : G,
      (∑ g : G, if h : x * g * x⁻¹ ∈ H then χ g⁻¹ * ψ ⟨x * g * x⁻¹, h⟩ else 0) =
        ∑ u : G, if h : u ∈ H then χ u⁻¹ * ψ ⟨u, h⟩ else 0 := fun x ↦ by
    let e : G ≃ G := ⟨fun u ↦ x⁻¹ * u * x, fun g ↦ x * g * x⁻¹, fun _ ↦ by group, fun _ ↦ by group⟩
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have he : x * (x⁻¹ * u * x) * x⁻¹ = u := by group
    have hinv : (x⁻¹ * u * x)⁻¹ = x⁻¹ * u⁻¹ * x⁻¹⁻¹ := by group
    have hχu : χ (e u)⁻¹ = χ u⁻¹ := hinv ▸ hχ x⁻¹ u⁻¹
    by_cases hu : u ∈ H
    · have heu : x * e u * x⁻¹ ∈ H := he.symm ▸ hu
      simp only [heu, hu, ↓reduceDIte, hχu]
      exact congrArg (χ u⁻¹ * ψ ·) (Subtype.ext he)
    · have heu : x * e u * x⁻¹ ∉ H := fun h ↦ hu (he ▸ h)
      simp only [heu, hu, ↓reduceDIte]
  have hsub : (∑ u : G, if h : u ∈ H then χ u⁻¹ * ψ ⟨u, h⟩ else 0) =
      ∑ h : H, χ (h⁻¹ : H).1 * ψ h := by
    let fG : G → K := fun u ↦ if h : u ∈ H then χ u⁻¹ * ψ ⟨u, h⟩ else 0
    have hfilt : (∑ u : G, fG u) = ∑ u ∈ Finset.univ.filter (· ∈ H), fG u := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ H
      · simp [fG, hu]
      · simp [fG, hu]
    change (∑ u : G, fG u) = _
    rw [hfilt]
    exact (Finset.sum_bij (fun (h : H) _ ↦ h.1)
      (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
      (fun h _ ↦ by simp [fG, h.2])).symm
  simp_rw [hinner, hsub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_eq : ∀ inst1 inst2 : Fintype H,
      (@Fintype.card H inst1 : K) = (@Fintype.card H inst2 : K) :=
    fun inst1 inst2 ↦ congrArg Nat.cast (@Fintype.card_congr H H inst1 inst2 (Equiv.refl H))
  rw [hcard_eq _ ‹Fintype H›]
  field_simp [hcardG]

/-! ### 2. Brauer Virtual Decompositions and Non-Abelian Realizations (`S₃` and `D₄`) -/
/-- Explicit `r`-term Brauer induction chart for a rank-`n` representation of `G` over `K`. -/
structure BrauerChart (G K : Type*) [Group G] [Field K] (r n : ℕ) where
  /-- Family of subgroups `H_j ≤ G` from which class functions are induced. -/
  subgroups : Fin r → Subgroup G
  /-- Integer virtual multiplicities `m_j ∈ ℤ` in the Brauer combination. -/
  mults : Fin r → ℤ
  /-- Component character functions `ψ_j : G → K` restricted to `subgroups j` upon induction. -/
  chars : Fin r → G → K
  /-- Target rank-`n` matrix representation `ρ : G →* GL_n(K)`. -/
  rep : G →* Matrix.GeneralLinearGroup (Fin n) K
/-- Extensionality principle for `BrauerChart`. -/
@[scoped ext] theorem BrauerChart.ext {G K : Type*} [Group G] [Field K] {r n : ℕ} {C₁ C₂ :
    BrauerChart G K r n} (hsub : C₁.subgroups = C₂.subgroups) (hmul : C₁.mults = C₂.mults) (hchr :
    C₁.chars = C₂.chars) (hrep : C₁.rep = C₂.rep) : C₁ = C₂ := by
  cases C₁
  cases C₂
  congr
/-- Virtual character `∑_{j : Fin r} m_j · Ind_{H_j}^G(ψ_j|_{H_j})` evaluated by a `BrauerChart`. -/
noncomputable def chartEval {G K : Type*} [Group G] [Fintype G] [Field K] [CharZero
    K] {r n : ℕ} (C : BrauerChart G K r n) (g : G) : K :=
  ∑ j : Fin r, (C.mults j : K) *
    inducedChar (C.subgroups j) (resChar (C.subgroups j) (C.chars j)) g
/-- Pointwise unfolding of `chartEval`. -/
@[scoped simp] theorem chartEval_apply {G K : Type*} [Group G] [Fintype G] [Field
    K] [CharZero K] {r n : ℕ} (C : BrauerChart G K r n) (g : G) : chartEval C g = ∑ j : Fin r,
    (C.mults j : K) * inducedChar (C.subgroups j) (resChar (C.subgroups j) (C.chars j)) g := rfl
/-- `chartEval C` is a class function on `G`. -/
theorem isClassFun_chartEval {G K : Type*} [Group G] [Fintype G] [Field K]
    [CharZero K] {r n : ℕ} (C : BrauerChart G K r n) : IsClassFun G K (chartEval C) :=
  isClassFun_sum Finset.univ fun j _ ↦
    isClassFun_smul (C.mults j : K) (isClassFun_induced (C.subgroups j) _)
private theorem chartEval_one {G K : Type*} [Group G] [Fintype G] [Field K]
    [CharZero K] {r n : ℕ} (C : BrauerChart G K r n) : chartEval C 1 = ∑ j : Fin r, (C.mults j : K)
    * (((C.subgroups j).index : K) * C.chars j 1) :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [inducedChar_one, resChar_apply, Subgroup.coe_one]
/-- Predicate asserting nilpotency of every `C.subgroups j` and `chartEval C = repChar C.rep`. -/
def IsNilpotentChart {G K : Type*} [Group G] [Fintype G] [Field K] [CharZero K] {r
    n : ℕ} (C : BrauerChart G K r n) : Prop :=
  (∀ j : Fin r, Group.IsNilpotent (C.subgroups j)) ∧ ∀ g : G, chartEval C g = repChar C.rep g
/-- Brauer virtual trace reconstruction of a class function `Θ` from `1_G = ∑_j m_j Ind(ψ_j)`. -/
theorem brauer_trace_recovery {G K : Type*} [Group G] [Fintype G] [Field K]
    [CharZero K] {r : ℕ} (H : Fin r → Subgroup G) (m : Fin r → ℤ) (ψ : (j : Fin r) → H j → K) (hone
    : ∀ g : G, (1 : K) = ∑ j : Fin r, (m j : K) * inducedChar (H j) (ψ j) g) {Θ : G → K} (hΘ :
    IsClassFun G K Θ) (g : G) : Θ g = ∑ j : Fin r, (m j : K) * inducedChar (H j) (fun h ↦ Θ h.1 * ψ
    j h) g := by
  calc
    Θ g = Θ g * ∑ j : Fin r, (m j : K) * inducedChar (H j) (ψ j) g := by rw [← hone g, mul_one]
    _ = ∑ j : Fin r, (m j : K) * (Θ g * inducedChar (H j) (ψ j) g) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : Fin r, (m j : K) * inducedChar (H j) (fun h ↦ Θ h.1 * ψ j h) g :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← inducedChar_mul_res (H j) hΘ (ψ j) g]
private theorem card_pair_subgroup {G : Type*} [Group G] (H : Subgroup G) {a b : G} (hab : a ≠ b)
    (hmem : ∀ g : G, g ∈ H ↔ g = a ∨ g = b) : Nat.card H = 2 := by
  let f : Fin 2 → H := ![⟨a, (hmem a).mpr (Or.inl rfl)⟩, ⟨b, (hmem b).mpr (Or.inr rfl)⟩]
  have hbij : Function.Bijective f := ⟨fun i j hij ↦ by
    fin_cases i
    · fin_cases j
      · rfl
      · exact absurd (congrArg Subtype.val hij) hab
    · fin_cases j
      · exact absurd (congrArg Subtype.val hij).symm hab
      · rfl, fun ⟨g, hg⟩ ↦ by
    rcases (hmem g).mp hg with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
private def s3Enum : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 0 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 5 => Equiv.swap 1 2 * Equiv.swap 0 1
private theorem s3Enum_bijective : Function.Bijective s3Enum := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨by decide, ?_⟩
  simp only [Fintype.card_perm, Fintype.card_fin]
  decide
private noncomputable def s3Equiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective s3Enum s3Enum_bijective
private theorem sum_perm_fin3 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    ∑ σ : Equiv.Perm (Fin 3), f σ = ∑ k : Fin 6, f (s3Enum k) := (Equiv.sum_comp s3Equiv f).symm
private theorem forall_perm_fin3 (P : Equiv.Perm (Fin 3) → Prop) (h : ∀ k : Fin 6, P (s3Enum k)) (σ
    : Equiv.Perm (Fin 3)) : P σ :=
  let ⟨k, hk⟩ := s3Enum_bijective.2 σ
  hk ▸ h k
private theorem forall_fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P
    4) (h5 : P 5) (k : Fin 6) : P k := by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
/-- Order-`2` transposition subgroup `{1, swap 0 1} ≤ Equiv.Perm (Fin 3)` fixing `2 : Fin 3`. -/
def s3SwapSubgroup : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.mk (Submonoid.mk (Subsemigroup.mk {σ | σ 2 = 2} fun {a b} ha hb ↦ by
      change a (b 2) = 2
      rw [hb, ha])
    rfl)
    fun {a} ha ↦ (Equiv.symm_apply_eq a).mpr ha.symm
/-- Decidable membership predicate on `s3SwapSubgroup`. -/
@[scoped simp] theorem mem_s3SwapSubgroup (σ : Equiv.Perm (Fin 3)) :
    σ ∈ s3SwapSubgroup ↔ σ 2 = 2 := Iff.rfl
private theorem mem_s3Swap_iff_eq (σ : Equiv.Perm (Fin 3)) : σ ∈ s3SwapSubgroup ↔ σ = 1 ∨ σ =
    Equiv.swap 0 1 :=
  forall_perm_fin3 (fun τ ↦ τ 2 = 2 ↔ τ = 1 ∨ τ = Equiv.swap 0 1)
    (forall_fin6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) σ
/-- `s3SwapSubgroup` coincides with `Subgroup.closure {Equiv.swap 0 1}`. -/
theorem s3SwapSubgroup_eq_closure : s3SwapSubgroup = Subgroup.closure {Equiv.swap 0 1} := by
  apply le_antisymm
  · intro σ hσ
    rcases (mem_s3Swap_iff_eq σ).mp hσ with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure rfl
  · rw [Subgroup.closure_le, Set.singleton_subset_iff]
    change (Equiv.swap (0 : Fin 3) 1) 2 = 2
    decide
private theorem card_s3Swap : Nat.card s3SwapSubgroup = 2 :=
  card_pair_subgroup s3SwapSubgroup (by decide) mem_s3Swap_iff_eq
private theorem card_perm_fin3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide
private theorem index_s3Alt : (alternatingGroup (Fin 3)).index = 2 := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap 0 1, by decide⟩
  change (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker.index = 2
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
  decide
private theorem card_s3Alt : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  have hm := Subgroup.card_mul_index (alternatingGroup (Fin 3))
  rw [index_s3Alt, card_perm_fin3] at hm
  omega
private theorem index_s3Swap : s3SwapSubgroup.index = 3 := by
  have hm := Subgroup.card_mul_index s3SwapSubgroup
  rw [card_s3Swap, card_perm_fin3] at hm
  omega
private theorem swap01_not_mem_alt : Equiv.swap (0 : Fin 3) 1 ∉ alternatingGroup (Fin 3) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide
private theorem cyc3_mem_alt : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 3)
    :=
  Equiv.Perm.mem_alternatingGroup.mpr (by decide)
/-- `alternatingGroup (Fin 3)` of order `3` is nilpotent. -/
theorem isNilpotent_s3Alt : Group.IsNilpotent (alternatingGroup (Fin 3)) := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (IsPGroup.of_card (by rw [card_s3Alt, pow_one] : _ = 3 ^ 1)).isNilpotent
/-- `s3SwapSubgroup` of order `2` is nilpotent. -/
theorem isNilpotent_s3Swap : Group.IsNilpotent s3SwapSubgroup := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (IsPGroup.of_card (by rw [card_s3Swap, pow_one] : _ = 2 ^ 1)).isNilpotent
/-- `Equiv.Perm (Fin 3)` is solvable. -/
theorem isSolvable_perm_fin3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have hnil : Group.IsNilpotent (alternatingGroup (Fin 3)) := isNilpotent_s3Alt
  exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype
    Equiv.Perm.sign (fun σ hσ ↦ ⟨⟨σ, hσ⟩, rfl⟩)
/-- `Equiv.Perm (Fin 3)` is NOT nilpotent. -/
theorem not_isNilpotent_perm3 : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := fun hnil ↦ by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hordτ : orderOf τ = 2 := orderOf_eq_prime (by decide) (by decide)
  have hordσ : orderOf σ = 3 := @orderOf_eq_prime _ _ σ 3 ⟨by decide⟩ (by decide) (by decide)
  have hcop : (orderOf τ).Coprime (orderOf σ) := by
    rw [hordτ, hordσ]
    decide
  exact (by decide : τ * σ ≠ σ * τ) (Group.IsNilpotent.commute_of_orderOf_coprime hcop)
/-- Standard `2`-dimensional reflection action of `Equiv.Perm (Fin 3)` on `(Fin 2 → K)`. -/
def s3ReflEndo (K : Type*) [Field K] (σ : Equiv.Perm (Fin 3)) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun x j :=
    if σ.symm j.castSucc = 0 then x 0 else if σ.symm j.castSucc = 1 then x 1 else -(x 0 + x 1)
  map_add' x y := funext fun j ↦ by
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · rfl
    · ring
  map_smul' c x := funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rfl
    · rfl
    · ring
private theorem s3ReflMat_one (K : Type*) [Field K] : LinearMap.toMatrix' (s3ReflEndo K 1) = (1 :
    Matrix (Fin 2) (Fin 2) K) := by
  have h1 : s3ReflEndo K 1 = LinearMap.id := LinearMap.ext fun _ ↦ funext fun j ↦ by
    fin_cases j
    · rfl
    · rfl
  rw [h1, LinearMap.toMatrix'_id]
private theorem s3ReflMat_mul (K : Type*) [Field K] (σ τ : Equiv.Perm (Fin 3)) :
    LinearMap.toMatrix' (s3ReflEndo K (σ * τ)) = LinearMap.toMatrix' (s3ReflEndo K σ) *
    LinearMap.toMatrix' (s3ReflEndo K τ) := by
  have hm : s3ReflEndo K (σ * τ) = (s3ReflEndo K σ).comp (s3ReflEndo K τ) := by
    refine LinearMap.ext fun x ↦ funext fun j ↦ ?_
    let lift : Fin 3 → K := fun k ↦ if k = 0 then x 0 else if k = 1 then x 1 else -(x 0 + x 1)
    let w : Fin 3 → K := fun k ↦ lift (τ.symm k)
    have hsum : w 0 + w 1 + w 2 = 0 := by
      rw [← Fin.sum_univ_three]
      change ∑ k : Fin 3, lift (τ.symm k) = 0
      rw [Equiv.sum_comp τ.symm, Fin.sum_univ_three]
      change x 0 + x 1 + -(x 0 + x 1) = 0
      ring
    have hw : ∀ k : Fin 3, (if k = 0 then w 0 else if k = 1 then w 1 else -(w 0 + w 1)) = w k :=
      fun k ↦ by
        fin_cases k
        · rfl
        · rfl
        · exact (eq_neg_of_add_eq_zero_right hsum).symm
    change lift ((σ * τ).symm j.castSucc) =
      if σ.symm j.castSucc = 0 then w 0 else if σ.symm j.castSucc = 1 then w 1 else -(w 0 + w 1)
    exact (hw (σ.symm j.castSucc)).symm
  rw [hm]
  exact LinearMap.toMatrix'_mul (s3ReflEndo K σ) (s3ReflEndo K τ)
/-- Irreducible `2`-dimensional reflection representation `Equiv.Perm (Fin 3) →* GL_2(K)`. -/
noncomputable def s3ReflRep (K : Type*) [Field K] : Equiv.Perm (Fin 3) →* Matrix.GeneralLinearGroup
    (Fin 2) K where
  toFun σ := ⟨LinearMap.toMatrix' (s3ReflEndo K σ), LinearMap.toMatrix' (s3ReflEndo K σ⁻¹),
    by rw [← s3ReflMat_mul, mul_inv_cancel, s3ReflMat_one],
    by rw [← s3ReflMat_mul, inv_mul_cancel, s3ReflMat_one]⟩
  map_one' := by exact Units.ext (s3ReflMat_one K)
  map_mul' σ τ := by exact Units.ext (s3ReflMat_mul K σ τ)
/-- Sign character `Equiv.Perm (Fin 3) → K` mapping even permutations to `1` and odd to `-1`. -/
def s3SignChar (K : Type*) [Field K] (σ : Equiv.Perm (Fin 3)) : K := ((Equiv.Perm.sign σ : ℤ) : K)
/-- `s3ReflRep ℚ` is non-abelian and non-diagonal (`swap 0 1` has `(0, 1)` entry `1`). -/
theorem s3ReflRep_noncomm : (s3ReflRep ℚ (Equiv.swap 0 1)).1 0 1 = 1 ∧ s3ReflRep ℚ (Equiv.swap 0 1)
    * s3ReflRep ℚ (Equiv.swap 1 2) ≠ s3ReflRep ℚ (Equiv.swap 1 2) * s3ReflRep ℚ (Equiv.swap 0 1)
    := by
  have hc1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 0 = 2 := by decide
  have hc2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1).symm 0 = 1 := by decide
  refine ⟨by simp [s3ReflRep, LinearMap.toMatrix'_apply, s3ReflEndo], fun hcomm ↦ ?_⟩
  have h00 : (s3ReflRep ℚ (Equiv.swap 0 1 * Equiv.swap 1 2)).1 0 0 =
      (s3ReflRep ℚ (Equiv.swap 1 2 * Equiv.swap 0 1)).1 0 0 := by rw [map_mul, map_mul, hcomm]
  have hlhs : (s3ReflRep ℚ (Equiv.swap 0 1 * Equiv.swap 1 2)).1 0 0 = -1 := by
    simp [s3ReflRep, LinearMap.toMatrix'_apply, s3ReflEndo, hc1]
  have hrhs : (s3ReflRep ℚ (Equiv.swap 1 2 * Equiv.swap 0 1)).1 0 0 = 0 := by
    simp [s3ReflRep, LinearMap.toMatrix'_apply, s3ReflEndo, hc2]
  linarith
private theorem repChar_s3Refl_basic (K : Type*) [Field K] : repChar (s3ReflRep K) 1 = 2 ∧ repChar
    (s3ReflRep K) (Equiv.swap 0 1) = 0 ∧ repChar (s3ReflRep K) (Equiv.swap 0 1 * Equiv.swap 1 2) =
    -1 := by
  have hc0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 0 = 2 := by decide
  have hc1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 1 = 0 := by decide
  exact ⟨by norm_num,
    by simp [repChar, s3ReflRep, Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix'_apply,
      s3ReflEndo],
    by simp [repChar, s3ReflRep, Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix'_apply,
      s3ReflEndo, hc0, hc1]⟩
private theorem inducedChar_s3Swap_vals (K : Type*) [Field K] [CharZero K] : inducedChar
    s3SwapSubgroup (fun _ ↦ (1 : K)) 1 = 3 ∧ inducedChar s3SwapSubgroup (fun _ ↦ (1 : K))
    (Equiv.swap 0 1) = 1 ∧ inducedChar s3SwapSubgroup (fun _ ↦ (1 : K)) (Equiv.swap 0 1 *
    Equiv.swap 1 2) = 0 := by
  classical
  have hcard : ∀ inst : Fintype s3SwapSubgroup, (@Fintype.card s3SwapSubgroup inst : K) = 2 :=
    fun inst ↦ by
      rw [← @Nat.card_eq_fintype_card s3SwapSubgroup inst, card_s3Swap]
      norm_num
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hsum_card : ∀ g : Equiv.Perm (Fin 3),
      (∑ x : Equiv.Perm (Fin 3), if _ : x * g * x⁻¹ ∈ s3SwapSubgroup then (1 : K) else 0) =
        ((Finset.univ.filter (fun k : Fin 6 ↦
          ((s3Enum k * g * (s3Enum k)⁻¹ : Equiv.Perm (Fin 3)) 2) = 2)).card : K) := fun g ↦ by
    rw [sum_perm_fin3]
    simp_rw [mem_s3SwapSubgroup, dite_eq_ite, Finset.sum_boole]
  refine ⟨by norm_num only [inducedChar_one, index_s3Swap], ?_, ?_⟩
  · unfold inducedChar
    rw [map_natCast, hcard _, hsum_card, (by decide : (Finset.univ.filter (fun k : Fin 6 ↦
      ((s3Enum k * Equiv.swap 0 1 * (s3Enum k)⁻¹ : Equiv.Perm (Fin 3)) 2) = 2)).card = 2),
      Nat.cast_ofNat]
    field_simp [h2]
  · unfold inducedChar
    rw [map_natCast, hcard _, hsum_card, (by decide : (Finset.univ.filter (fun k : Fin 6 ↦
      ((s3Enum k * (Equiv.swap 0 1 * Equiv.swap 1 2) * (s3Enum k)⁻¹ : Equiv.Perm (Fin 3)) 2) =
        2)).card = 0), Nat.cast_zero, mul_zero]
private theorem eq_of_s3_classFun {K : Type*} {f₁ f₂ : Equiv.Perm (Fin 3) → K} (hf₁ : IsClassFun
    (Equiv.Perm (Fin 3)) K f₁) (hf₂ : IsClassFun (Equiv.Perm (Fin 3)) K f₂) (h1 : f₁ 1 = f₂ 1) (hsw
    : f₁ (Equiv.swap 0 1) = f₂ (Equiv.swap 0 1)) (hcyc : f₁ (Equiv.swap 0 1 * Equiv.swap 1 2) = f₂
    (Equiv.swap 0 1 * Equiv.swap 1 2)) (σ : Equiv.Perm (Fin 3)) : f₁ σ = f₂ σ := by
  refine forall_perm_fin3 (fun τ ↦ f₁ τ = f₂ τ) (forall_fin6 h1 hsw ?_ ?_ hcyc ?_) σ
  · rw [← (by decide : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 *
      (Equiv.swap 0 2)⁻¹ = s3Enum 2), hf₁, hf₂, hsw]
  · rw [← (by decide : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 *
      (Equiv.swap 1 2)⁻¹ = s3Enum 3), hf₁, hf₂, hsw]
  · rw [← (by decide : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) *
      (Equiv.swap 0 1)⁻¹ = s3Enum 5), hf₁, hf₂, hcyc]
/-- Rational Artin identity `2 · 1_{S₃} = Ind_{A₃}(1) + 2 · Ind_{C₂}(1) - Ind_{⊥}(1)`. -/
theorem s3_artin_rational_two {K : Type*} [Field K] [CharZero K] (σ : Equiv.Perm (Fin 3)) : (2 : K)
    = inducedChar (alternatingGroup (Fin 3)) (fun _ ↦ 1) σ + 2 * inducedChar s3SwapSubgroup (fun _
    ↦ 1) σ - inducedChar (⊥ : Subgroup (Equiv.Perm (Fin 3))) (fun _ ↦ 1) σ := by
  obtain ⟨hs1, hssw, hscyc⟩ := inducedChar_s3Swap_vals K
  refine eq_of_s3_classFun (isClassFun_const 2)
    (isClassFun_sub (isClassFun_add (isClassFun_induced _ _)
      (isClassFun_smul 2 (isClassFun_induced _ _))) (isClassFun_induced _ _)) ?_ ?_ ?_ σ
  · norm_num only [hs1, inducedChar_one, Subgroup.index_bot, index_s3Alt, card_perm_fin3]
  · norm_num only [inducedChar_normal_not_mem _ _ swap01_not_mem_alt, hssw,
      inducedChar_bot_ne _ (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1)]
  · norm_num only [inducedChar_normal_const _ _ cyc3_mem_alt, index_s3Alt, hscyc,
      inducedChar_bot_ne _ (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ 1)]
/-- Primitive complex cube root of unity `ω = (-1 + i √3) / 2 ∈ ℂ`. -/
noncomputable def cubeRootUnity : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
/-- Cyclotomic relation `ω² + ω + 1 = 0` for `cubeRootUnity`. -/
theorem cubeRootUnity_quad : cubeRootUnity ^ 2 + cubeRootUnity + 1 = 0 := by
  unfold cubeRootUnity
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc
    ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2 + (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 + 1 =
        (3 + Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4 := by ring
    _ = 0 := by norm_num only [Complex.I_sq, h3]
/-- Cyclotomic character extension on `Equiv.Perm (Fin 3)` mapping `(0 1 2) ↦ ω`, `(0 2 1) ↦ ω²`. -/
noncomputable def s3CycFun (ω : ℂ) (σ : Equiv.Perm (Fin 3)) : ℂ :=
  if σ = 1 then 1 else if σ = Equiv.swap 0 1 * Equiv.swap 1 2 then ω
  else if σ = Equiv.swap 1 2 * Equiv.swap 0 1 then ω ^ 2 else 0
/-- Inducing `s3CycFun cubeRootUnity` from `A₃` to `S₃` recovers `repChar (s3ReflRep ℂ)`. -/
theorem inducedChar_s3Alt_cyc_eq (σ : Equiv.Perm (Fin 3)) : inducedChar (alternatingGroup (Fin 3))
    (resChar (alternatingGroup (Fin 3)) (s3CycFun cubeRootUnity)) σ = repChar (s3ReflRep ℂ) σ := by
  classical
  obtain ⟨hr1, hrsw, hrcyc⟩ := repChar_s3Refl_basic ℂ
  refine eq_of_s3_classFun (isClassFun_induced _ _) (isClassFun_repChar _) ?_ ?_ ?_ σ
  · rw [inducedChar_one, index_s3Alt, resChar_apply, Subgroup.coe_one, hr1]
    simp [s3CycFun]
  · rw [inducedChar_normal_not_mem _ _ swap01_not_mem_alt, hrsw]
  · let c1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let c2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    have hcardA : ∀ inst : Fintype (alternatingGroup (Fin 3)),
        (@Fintype.card (alternatingGroup (Fin 3)) inst : ℂ) = 3 := fun inst ↦ by
      rw [← @Nat.card_eq_fintype_card (alternatingGroup (Fin 3)) inst, card_s3Alt]
      norm_num
    have m2 : c2 ∈ alternatingGroup (Fin 3) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
    unfold inducedChar
    rw [map_natCast, hcardA _, sum_perm_fin3, Fin.sum_univ_six,
      show Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = c1 from rfl,
      (by decide : s3Enum 0 * c1 * (s3Enum 0)⁻¹ = c1),
      (by decide : s3Enum 1 * c1 * (s3Enum 1)⁻¹ = c2),
      (by decide : s3Enum 2 * c1 * (s3Enum 2)⁻¹ = c2),
      (by decide : s3Enum 3 * c1 * (s3Enum 3)⁻¹ = c2),
      (by decide : s3Enum 4 * c1 * (s3Enum 4)⁻¹ = c1),
      (by decide : s3Enum 5 * c1 * (s3Enum 5)⁻¹ = c1)]
    simp only [show c1 ∈ alternatingGroup (Fin 3) from cyc3_mem_alt, m2, ↓reduceDIte,
      resChar_apply, s3CycFun, show Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = c1 from rfl,
      show Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = c2 from rfl, ↓reduceIte]
    rw [show repChar (s3ReflRep ℂ) c1 = -1 from hrcyc]
    calc
      (3 : ℂ)⁻¹ * (cubeRootUnity + cubeRootUnity ^ 2 + cubeRootUnity ^ 2 +
          cubeRootUnity ^ 2 + cubeRootUnity + cubeRootUnity) =
          (cubeRootUnity ^ 2 + cubeRootUnity + 1) - 1 := by ring
      _ = -1 := by norm_num only [cubeRootUnity_quad]
/-- Three-subgroup `(A₃, C₂, ⊥)` integer Brauer decomposition of `1_{S₃}` over `ℂ`. -/
theorem s3_brauer_three_sub (σ : Equiv.Perm (Fin 3)) : (1 : ℂ) = inducedChar (alternatingGroup (Fin
    3)) (fun h ↦ 1 + s3CycFun cubeRootUnity h.1) σ + inducedChar s3SwapSubgroup (fun _ ↦ 1) σ -
    inducedChar (⊥ : Subgroup (Equiv.Perm (Fin 3))) (fun _ ↦ 1) σ := by
  obtain ⟨hs1, hssw, hscyc⟩ := inducedChar_s3Swap_vals ℂ
  obtain ⟨hr1, hrsw, hrcyc⟩ := repChar_s3Refl_basic ℂ
  have hf : ∀ τ : Equiv.Perm (Fin 3),
      inducedChar (alternatingGroup (Fin 3)) (fun h ↦ (1 : ℂ) + s3CycFun cubeRootUnity h.1) τ =
        inducedChar (alternatingGroup (Fin 3)) (fun _ ↦ 1) τ + repChar (s3ReflRep ℂ) τ := fun τ ↦ by
    rw [show (fun h : alternatingGroup (Fin 3) ↦ (1 : ℂ) + s3CycFun cubeRootUnity h.1) =
      fun h ↦ (1 : ℂ) + resChar (alternatingGroup (Fin 3)) (s3CycFun cubeRootUnity) h from rfl,
      inducedChar_add, inducedChar_s3Alt_cyc_eq]
  simp_rw [hf]
  refine eq_of_s3_classFun (isClassFun_const 1)
    (isClassFun_sub (isClassFun_add (isClassFun_add (isClassFun_induced _ _)
      (isClassFun_repChar _)) (isClassFun_induced _ _)) (isClassFun_induced _ _)) ?_ ?_ ?_ σ
  · norm_num only [hs1, hr1, inducedChar_one, Subgroup.index_bot, index_s3Alt, card_perm_fin3]
  · norm_num only [inducedChar_normal_not_mem _ _ swap01_not_mem_alt, hrsw, hssw,
      inducedChar_bot_ne _ (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1)]
  · norm_num only [inducedChar_normal_const _ _ cyc3_mem_alt, index_s3Alt, hrcyc, hscyc,
      inducedChar_bot_ne _ (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ 1)]
/-- Closed `0`-binder `BrauerChart` realization 1 on `Equiv.Perm (Fin 3)` over `ℂ` of rank `2`. -/
noncomputable def s3BrauerChart : BrauerChart (Equiv.Perm (Fin 3)) ℂ 3 2 where
  subgroups := ![alternatingGroup (Fin 3), s3SwapSubgroup, ⊥]
  mults := ![1, 1, -1]
  chars := ![(fun g ↦ repChar (s3ReflRep ℂ) g * (1 + s3CycFun cubeRootUnity g)),
    repChar (s3ReflRep ℂ), repChar (s3ReflRep ℂ)]
  rep := s3ReflRep ℂ
/-- `s3BrauerChart` satisfies `IsNilpotentChart` and exercises all four `BrauerChart` fields. -/
theorem isNilpotentChart_s3 : s3BrauerChart.subgroups 0 = alternatingGroup (Fin 3) ∧
    s3BrauerChart.mults 2 = -1 ∧ s3BrauerChart.chars 1 1 = 2 ∧ IsNilpotentChart s3BrauerChart := by
  refine ⟨rfl, rfl, by simp [s3BrauerChart], ⟨fun j ↦ ?_, fun σ ↦ ?_⟩⟩
  · fin_cases j
    · exact isNilpotent_s3Alt
    · exact isNilpotent_s3Swap
    · change Group.IsNilpotent (⊥ : Subgroup (Equiv.Perm (Fin 3)))
      exact inferInstance
  · have hcf := isClassFun_repChar (s3ReflRep ℂ)
    have htriv : ∀ H : Subgroup (Equiv.Perm (Fin 3)),
        inducedChar H (resChar H (repChar (s3ReflRep ℂ))) σ =
          repChar (s3ReflRep ℂ) σ * inducedChar H (fun _ ↦ 1) σ := fun H ↦ by
      rw [show resChar H (repChar (s3ReflRep ℂ)) = fun h ↦ repChar (s3ReflRep ℂ) h.1 * 1 from
        funext fun _ ↦ (mul_one _).symm, inducedChar_mul_res H hcf]
    rw [chartEval_apply, Fin.sum_univ_three]
    change (((1 : ℤ) : ℂ) * inducedChar (alternatingGroup (Fin 3))
          (fun h ↦ repChar (s3ReflRep ℂ) h.1 * (1 + s3CycFun cubeRootUnity h.1)) σ +
        ((1 : ℤ) : ℂ) * inducedChar s3SwapSubgroup
          (resChar s3SwapSubgroup (repChar (s3ReflRep ℂ))) σ) +
      ((-1 : ℤ) : ℂ) * inducedChar (⊥ : Subgroup (Equiv.Perm (Fin 3)))
        (resChar ⊥ (repChar (s3ReflRep ℂ))) σ = repChar (s3ReflRep ℂ) σ
    rw [inducedChar_mul_res _ hcf, htriv s3SwapSubgroup, htriv ⊥]
    push_cast
    calc
      _ = repChar (s3ReflRep ℂ) σ *
            (inducedChar (alternatingGroup (Fin 3)) (fun h ↦ 1 + s3CycFun cubeRootUnity h.1) σ +
              inducedChar s3SwapSubgroup (fun _ ↦ 1) σ -
              inducedChar (⊥ : Subgroup (Equiv.Perm (Fin 3))) (fun _ ↦ 1) σ) := by ring
      _ = repChar (s3ReflRep ℂ) σ := by rw [← s3_brauer_three_sub σ, mul_one]
/-- Sharpness counterexample `BrauerChart` on `Equiv.Perm (Fin 3)` with `mults = ![1, 2, -1]`. -/
noncomputable def s3SkewChart : BrauerChart (Equiv.Perm (Fin 3)) ℂ 3 2 where
  subgroups := s3BrauerChart.subgroups
  mults := ![1, 2, -1]
  chars := s3BrauerChart.chars
  rep := s3ReflRep ℂ
/-- Perturbing the Brauer multiplicity on `C₂` breaks trace recovery (`¬ IsNilpotentChart`). -/
theorem not_isNilpotentChart_skew : ¬ IsNilpotentChart s3SkewChart := by
  rintro ⟨_, htr⟩
  have hzero : chartEval s3SkewChart 1 - chartEval s3BrauerChart 1 = 0 := by
    rw [htr 1, isNilpotentChart_s3.2.2.2.2 1]
    simp [s3SkewChart, s3BrauerChart]
  have hdiff : chartEval s3SkewChart 1 - chartEval s3BrauerChart 1 = 6 := by
    rw [chartEval_one, chartEval_one, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp only [s3SkewChart, s3BrauerChart, Matrix.cons_val_zero, Matrix.cons_val_one]
    change ((((1 : ℤ) : ℂ) * _ + ((2 : ℤ) : ℂ) * ((s3SwapSubgroup.index : ℂ) *
          repChar (s3ReflRep ℂ) 1)) + ((-1 : ℤ) : ℂ) * _) -
      ((((1 : ℤ) : ℂ) * _ + ((1 : ℤ) : ℂ) * ((s3SwapSubgroup.index : ℂ) *
          repChar (s3ReflRep ℂ) 1)) + ((-1 : ℤ) : ℂ) * _) = 6
    push_cast
    rw [index_s3Swap, repChar_one]
    ring
  exact (by norm_num : (0 : ℂ) ≠ 6) (hzero ▸ hdiff)
/-- `DihedralGroup 4` of order `8 = 2³` is a finite `2`-group and hence nilpotent. -/
scoped instance instNilpotentD4 : Group.IsNilpotent (DihedralGroup 4) := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (IsPGroup.of_card (by norm_num only [DihedralGroup.nat_card] : _ = 2 ^ 3)).isNilpotent
private theorem pow_mod_eq_of_pow_eq_one {M : Type*} [Monoid M] {r : M} {n : ℕ} (hr : r ^ n = 1) (m
    : ℕ) : r ^ (m % n) = r ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, hr, one_pow, one_mul]
private theorem zmod_pow_add {G : Type*} [Group G] {n : ℕ} [NeZero n] {r : G} (hr : r ^ n = 1) (i j
    : ZMod n) : r ^ (i + j).val = r ^ i.val * r ^ j.val := by
  rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one hr, pow_add]
private theorem zmod_pow_neg {G : Type*} [Group G] {n : ℕ} [NeZero n] {r : G} (hr : r ^ n = 1) (i :
    ZMod n) : r ^ (-i).val = (r ^ i.val)⁻¹ := by
  apply mul_right_cancel (b := r ^ i.val)
  rw [← zmod_pow_add hr (-i) i, neg_add_cancel, ZMod.val_zero, pow_zero, inv_mul_cancel]
private theorem pow_conj_of_mul_eq_inv {G : Type*} [Group G] {r s : G} (hrs : r * s = s * r⁻¹) (k :
    ℕ) : r ^ k * s = s * (r ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      r ^ (k + 1) * s = (r ^ k * s) * r⁻¹ := by rw [pow_succ, mul_assoc, hrs, mul_assoc]
      _ = s * (r ^ (k + 1))⁻¹ := by rw [ih, mul_assoc, pow_succ', mul_inv_rev]
/-- Universal homomorphism `DihedralGroup n →* G` from `r^n = 1`, `s*s = 1`, `r*s = s*r⁻¹`. -/
def dihedralLift {G : Type*} [Group G] {n : ℕ} [NeZero n] (r s : G) (hr : r ^ n = 1) (hs : s * s =
    1) (hrs : r * s = s * r⁻¹) : DihedralGroup n →* G where
  toFun
    | DihedralGroup.r i => r ^ i.val
    | DihedralGroup.sr i => s * r ^ i.val
  map_one' := by
    change r ^ (0 : ZMod n).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' x y := by
    have hs_inv : ∀ a : G, s * (s * a) = a := fun a ↦ by rw [← mul_assoc, hs, one_mul]
    rcases x with i | i
    · rcases y with j | j
      · rw [DihedralGroup.r_mul_r]
        exact zmod_pow_add hr i j
      · rw [DihedralGroup.r_mul_sr, sub_eq_add_neg]
        change s * r ^ (j + -i).val = r ^ i.val * (s * r ^ j.val)
        rw [← mul_assoc, pow_conj_of_mul_eq_inv hrs i.val, ← zmod_pow_neg hr i,
          mul_assoc, ← zmod_pow_add hr (-i) j, add_comm]
    · rcases y with j | j
      · rw [DihedralGroup.sr_mul_r]
        change s * r ^ (i + j).val = s * r ^ i.val * r ^ j.val
        rw [zmod_pow_add hr i j, mul_assoc]
      · rw [DihedralGroup.sr_mul_sr, sub_eq_add_neg]
        change r ^ (j + -i).val = s * r ^ i.val * (s * r ^ j.val)
        calc
          r ^ (j + -i).val = r ^ (-i).val * r ^ j.val := by rw [add_comm, zmod_pow_add hr (-i) j]
          _ = s * ((s * (r ^ i.val)⁻¹) * r ^ j.val) := by
            rw [← hs_inv (r ^ (-i).val * r ^ j.val), zmod_pow_neg hr i, mul_assoc]
          _ = s * r ^ i.val * (s * r ^ j.val) := by
            rw [← pow_conj_of_mul_eq_inv hrs i.val]
            group
/-- Standard `2`-dimensional faithful dihedral representation `DihedralGroup 4 →* GL_2(K)`. -/
def d4DihedralRep (K : Type*) [Field K] : DihedralGroup 4 →* Matrix.GeneralLinearGroup (Fin 2) K :=
  dihedralLift
    ⟨Matrix.of ![![0, -1], ![1, 0]], Matrix.of ![![0, 1], ![-1, 0]],
      by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
    ⟨Matrix.of ![![1, 0], ![0, -1]], Matrix.of ![![1, 0], ![0, -1]],
      by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
    (Units.ext (by simp [pow_succ, Matrix.one_fin_two]))
    (Units.ext (by simp [Matrix.one_fin_two])) (Units.ext (by simp))
/-- `d4DihedralRep ℚ` is non-diagonal (`r 1` has `(0, 1)` entry `-1`) and non-abelian. -/
theorem d4DihedralRep_noncomm : (d4DihedralRep ℚ (DihedralGroup.r 1)).1 0 1 = -1 ∧ d4DihedralRep ℚ
    (DihedralGroup.r 1) * d4DihedralRep ℚ (DihedralGroup.sr 0) ≠ d4DihedralRep ℚ (DihedralGroup.sr
    0) * d4DihedralRep ℚ (DihedralGroup.r 1) := by
  have hr1 : (d4DihedralRep ℚ (DihedralGroup.r 1)).1 = Matrix.of ![![0, -1], ![1, 0]] := by
    change Matrix.of ![![(0 : ℚ), -1], ![1, 0]] ^ (1 : ℕ) = _
    simp
  have hsr0 : (d4DihedralRep ℚ (DihedralGroup.sr 0)).1 = Matrix.of ![![1, 0], ![0, -1]] := by
    change Matrix.of ![![(1 : ℚ), 0], ![0, -1]] * Matrix.of ![![0, -1], ![1, 0]] ^ (0 : ℕ) = _
    simp
  refine ⟨by simp [hr1], fun hcomm ↦ ?_⟩
  have h01 := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ u.1 0 1) hcomm
  rw [Units.val_mul, Units.val_mul, hr1, hsr0] at h01
  norm_num [Matrix.mul_fin_two] at h01
/-- Reflection sign character `DihedralGroup 4 →* ℤˣ` (`r i ↦ 1`, `sr i ↦ -1`). -/
def d4ReflSign : DihedralGroup 4 →* ℤˣ := dihedralLift 1 (-1) (by decide) (by decide) (by decide)
/-- Rotation parity character `DihedralGroup 4 →* ℤˣ` (`r i ↦ (-1)^i`, `sr i ↦ (-1)^i`). -/
def d4RotSign : DihedralGroup 4 →* ℤˣ := dihedralLift (-1) 1 (by decide) (by decide) (by decide)
/-- Cyclic rotation subgroup `C₄ = ker(d4ReflSign) ≤ DihedralGroup 4` of order `4`. -/
def d4RotSub : Subgroup (DihedralGroup 4) := d4ReflSign.ker
/-- First Klein four subgroup `V₁ = ker(d4RotSign) ≤ DihedralGroup 4` of order `4`. -/
def d4KleinOne : Subgroup (DihedralGroup 4) := d4RotSign.ker
/-- Integer sign function on `DihedralGroup 4` restricting to characters on `V₁`, `V₂`, `Z(D₄)`. -/
def d4HalfSign : DihedralGroup 4 → ℤ
  | DihedralGroup.r i => if i = 0 ∨ i = 1 then 1 else -1
  | DihedralGroup.sr i => if i = 0 ∨ i = 1 then 1 else -1
/-- Closed `0`-binder `BrauerChart` realization 2 on `DihedralGroup 4` over `ℚ` of rank `2`. -/
def d4BrauerChart : BrauerChart (DihedralGroup 4) ℚ 3 2 where
  subgroups := ![d4KleinOne, (d4ReflSign * d4RotSign).ker, d4RotSub ⊓ d4KleinOne]
  mults := ![2, 1, -1]
  chars := ![fun g ↦ (d4HalfSign g : ℚ),
    fun g ↦ ((d4HalfSign g * (d4ReflSign g : ℤ) : ℤ) : ℚ),
    fun g ↦ ((d4HalfSign g * (d4RotSign g : ℤ) : ℤ) : ℚ)]
  rep := d4DihedralRep ℚ
private def sumD4Int (f : DihedralGroup 4 → ℤ) : ℤ :=
  f (DihedralGroup.r 0) + f (DihedralGroup.r 1) + f (DihedralGroup.r 2) + f (DihedralGroup.r 3) +
    f (DihedralGroup.sr 0) + f (DihedralGroup.sr 1) +
    f (DihedralGroup.sr 2) + f (DihedralGroup.sr 3)
private theorem card_d4_ker (φ : DihedralGroup 4 →* ℤˣ) (h1 : φ (DihedralGroup.r 1) = -1) :
    Nat.card φ.ker = 4 := by
  have hsurj : Function.Surjective φ := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨DihedralGroup.r 1, h1⟩
  have hidx : φ.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
      Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    decide
  have hm := Subgroup.card_mul_index φ.ker
  rw [hidx, DihedralGroup.nat_card] at hm
  omega
private theorem mem_d4Center_iff (g : DihedralGroup 4) : g ∈ d4RotSub ⊓ d4KleinOne ↔ g =
    DihedralGroup.r 0 ∨ g = DihedralGroup.r 2 := by
  change (d4ReflSign g = 1 ∧ d4RotSign g = 1) ↔ _
  rcases g with i | i
  · fin_cases i
    · decide
    · decide
    · decide
    · decide
  · fin_cases i
    · decide
    · decide
    · decide
    · decide
private def d4TrInt : DihedralGroup 4 → ℤ
  | DihedralGroup.r i => if i = 0 then 2 else if i = 2 then -2 else 0
  | DihedralGroup.sr _ => 0
private theorem repChar_d4_eq_int (g : DihedralGroup 4) : repChar (d4DihedralRep ℚ) g = (d4TrInt g
    : ℚ) := by
  let R : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, -1], ![1, 0]]
  let S : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, -1]]
  rcases g with i | i
  · fin_cases i
    · change repChar (d4DihedralRep ℚ) 1 = (d4TrInt (DihedralGroup.r 0) : ℚ)
      simp [d4TrInt]
    · change (R ^ (1 : ℕ)).trace = (0 : ℚ)
      simp [R, Matrix.trace]
    · change (R ^ (2 : ℕ)).trace = (-2 : ℚ)
      simp [R, pow_succ, Matrix.trace]
      norm_num
    · change (R ^ (3 : ℕ)).trace = (0 : ℚ)
      simp [R, pow_succ, Matrix.trace]
  · fin_cases i
    · change (S * R ^ (0 : ℕ)).trace = _
      simp [R, S, Matrix.trace, d4TrInt]
    · change (S * R ^ (1 : ℕ)).trace = _
      simp [R, S, Matrix.trace, d4TrInt]
    · change (S * R ^ (2 : ℕ)).trace = _
      simp [R, S, pow_succ, Matrix.trace, d4TrInt]
    · change (S * R ^ (3 : ℕ)).trace = _
      simp [R, S, pow_succ, Matrix.trace, d4TrInt]
private theorem inducedChar_d4_int (H : Subgroup (DihedralGroup 4)) (P : DihedralGroup 4 → Prop)
    [DecidablePred P] (hiff : ∀ u, u ∈ H ↔ P u) (φ : DihedralGroup 4 → ℤ) (g : DihedralGroup 4) :
    inducedChar H (resChar H (fun u ↦ (φ u : ℚ))) g = (Nat.card H : ℚ)⁻¹ * (sumD4Int (fun x ↦ if P
    (x * g * x⁻¹) then φ (x * g * x⁻¹) else 0) : ℚ) := by
  classical
  let f : DihedralGroup 4 → ℤ := fun x ↦ if P (x * g * x⁻¹) then φ (x * g * x⁻¹) else 0
  unfold inducedChar
  have hc : ∀ inst : Fintype H, (@Fintype.card H inst : ℚ) = (Nat.card H : ℚ) :=
    fun inst ↦ by rw [@Nat.card_eq_fintype_card H inst]
  have hsum : (∑ x : DihedralGroup 4, if h : x * g * x⁻¹ ∈ H
      then resChar H (fun u ↦ (φ u : ℚ)) ⟨x * g * x⁻¹, h⟩ else 0) =
      ∑ x : DihedralGroup 4, (f x : ℚ) := Finset.sum_congr rfl fun x _ ↦ by
    by_cases hp : P (x * g * x⁻¹)
    · have hm : x * g * x⁻¹ ∈ H := (hiff _).mpr hp
      simp only [f, hm, hp, ↓reduceDIte, ↓reduceIte, resChar_apply]
    · have hm : x * g * x⁻¹ ∉ H := fun h ↦ hp ((hiff _).mp h)
      simp only [f, hm, hp, ↓reduceDIte, ↓reduceIte, Int.cast_zero]
  rw [map_natCast, hc _, hsum, ← Equiv.sum_comp DihedralGroup.equivSum.symm, Fintype.sum_sum_type]
  congr 1
  change (∑ i : Fin 4, (f (DihedralGroup.r (i.val : ZMod 4)) : ℚ)) +
    ∑ i : Fin 4, (f (DihedralGroup.sr (i.val : ZMod 4)) : ℚ) = _
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  change (f (DihedralGroup.r 0) : ℚ) + f (DihedralGroup.r 1) + f (DihedralGroup.r 2) +
      f (DihedralGroup.r 3) + ((f (DihedralGroup.sr 0) : ℚ) + f (DihedralGroup.sr 1) +
        f (DihedralGroup.sr 2) + f (DihedralGroup.sr 3)) = (sumD4Int f : ℚ)
  unfold sumD4Int
  push_cast
  ring
/-- `d4BrauerChart` satisfies `IsNilpotentChart` over `ℚ` and exercises all four struct fields. -/
theorem isNilpotentChart_d4 : d4BrauerChart.subgroups 0 = d4KleinOne ∧ d4BrauerChart.mults 2 = -1 ∧
    d4BrauerChart.chars 0 1 = 1 ∧ IsNilpotentChart d4BrauerChart := by
  have hev0 : d4BrauerChart.chars 0 1 = 1 := by
    change (d4HalfSign (DihedralGroup.r 0) : ℚ) = 1
    decide
  refine ⟨rfl, rfl, hev0, ⟨fun _ ↦ inferInstance, fun g ↦ ?_⟩⟩
  let s1 : ℤ := sumD4Int fun x ↦
    if (d4RotSign (x * g * x⁻¹) : ℤ) = 1 then d4HalfSign (x * g * x⁻¹) else 0
  let s2 : ℤ := sumD4Int fun x ↦ if ((d4ReflSign * d4RotSign) (x * g * x⁻¹) : ℤ) = 1
    then d4HalfSign (x * g * x⁻¹) * (d4ReflSign (x * g * x⁻¹) : ℤ) else 0
  let s3 : ℤ := sumD4Int fun x ↦
    if x * g * x⁻¹ = DihedralGroup.r 0 ∨ x * g * x⁻¹ = DihedralGroup.r 2
    then d4HalfSign (x * g * x⁻¹) * (d4RotSign (x * g * x⁻¹) : ℤ) else 0
  have hid_int : 2 * s1 + s2 - 2 * s3 = 4 * d4TrInt g := by
    dsimp only [s1, s2, s3]
    rcases g with i | i
    · fin_cases i
      · decide
      · decide
      · decide
      · decide
    · fin_cases i
      · decide
      · decide
      · decide
      · decide
  rw [chartEval_apply, Fin.sum_univ_three]
  change (((2 : ℤ) : ℚ) * inducedChar d4KleinOne (resChar d4KleinOne fun u ↦ (d4HalfSign u : ℚ)) g +
      ((1 : ℤ) : ℚ) * inducedChar (d4ReflSign * d4RotSign).ker (resChar _
        fun u ↦ ((d4HalfSign u * (d4ReflSign u : ℤ) : ℤ) : ℚ)) g) +
    ((-1 : ℤ) : ℚ) * inducedChar (d4RotSub ⊓ d4KleinOne) (resChar _
      fun u ↦ ((d4HalfSign u * (d4RotSign u : ℤ) : ℤ) : ℚ)) g = repChar (d4DihedralRep ℚ) g
  rw [inducedChar_d4_int d4KleinOne _ (fun _ ↦ Units.ext_iff) d4HalfSign g,
    inducedChar_d4_int (d4ReflSign * d4RotSign).ker _ (fun _ ↦ Units.ext_iff)
      (fun u ↦ d4HalfSign u * (d4ReflSign u : ℤ)) g,
    inducedChar_d4_int (d4RotSub ⊓ d4KleinOne) _ mem_d4Center_iff
      (fun u ↦ d4HalfSign u * (d4RotSign u : ℤ)) g,
    show Nat.card d4KleinOne = 4 from card_d4_ker d4RotSign (by decide),
    card_d4_ker (d4ReflSign * d4RotSign) (by decide),
    card_pair_subgroup (d4RotSub ⊓ d4KleinOne) (by decide) mem_d4Center_iff, repChar_d4_eq_int]
  have hcast : ((2 * s1 + s2 - 2 * s3 : ℤ) : ℚ) = ((4 * d4TrInt g : ℤ) : ℚ) :=
    congrArg Int.cast hid_int
  push_cast at hcast ⊢
  linarith

/-! ### 3. Virtual Norm-One Irreducibility Criterion -/
/-- Integer virtual linear combination `∑_{i : Fin r} c_i χ_i` of characters `χ_i : G → K`. -/
def virtualCombo {G K : Type*} [Field K] {r : ℕ}
    (χ : Fin r → G → K) (c : Fin r → ℤ) (g : G) : K := ∑ i : Fin r, (c i : K) * χ i g
/-- Pointwise evaluation of `virtualCombo`. -/
@[scoped simp] theorem virtualCombo_apply {G K : Type*} [Field K] {r : ℕ} (χ : Fin r → G → K) (c :
    Fin r → ℤ) (g : G) : virtualCombo χ c g = ∑ i : Fin r, (c i : K) * χ i g := rfl
private theorem isClassFun_virtualCombo {G K : Type*} [Group G] [Field K] {r : ℕ} {χ : Fin r → G →
    K} (hχ : ∀ i : Fin r, IsClassFun G K (χ i)) (c : Fin r → ℤ) : IsClassFun G K (virtualCombo χ c)
    :=
  isClassFun_sum Finset.univ fun i _ ↦ isClassFun_smul (c i : K) (hχ i)
/-- Orthonormality predicate `⟨χ_i, χ_j⟩_G = δ_{i, j}` for a family `χ : Fin r → G → K`. -/
def IsOrthonormal (G : Type*) {K : Type*} [Group G] [Fintype G] [Field K] [CharZero K] {r : ℕ} (χ :
    Fin r → G → K) : Prop :=
  ∀ i j : Fin r, charInner G (χ i) (χ j) = if i = j then 1 else 0
/-- Bilinear inner-product identity on `virtualCombo` for an orthonormal family `χ`. -/
theorem charInner_virtualCombo {G K : Type*} [Group G] [Fintype G] [Field K] [CharZero K] {r : ℕ}
    {χ : Fin r → G → K} (hortho : IsOrthonormal G χ) (c₁ c₂ : Fin r → ℤ) : charInner G
    (virtualCombo χ c₁) (virtualCombo χ c₂) = ∑ i : Fin r, (c₁ i : K) * (c₂ i : K) := by
  unfold virtualCombo
  rw [charInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [charInner_sum_right]
  have hterm : ∀ j : Fin r,
      charInner G (fun g ↦ (c₁ i : K) * χ i g) (fun g ↦ (c₂ j : K) * χ j g) =
        if i = j then (c₁ i : K) * (c₂ j : K) else 0 := fun j ↦ by
    have hmul : charInner G (fun g ↦ (c₁ i : K) * χ i g) (fun g ↦ (c₂ j : K) * χ j g) =
        (c₁ i : K) * (c₂ j : K) * charInner G (χ i) (χ j) := by
      unfold charInner
      have hs : (∑ g : G, ((c₁ i : K) * χ i g⁻¹) * ((c₂ j : K) * χ j g)) =
          (c₁ i : K) * (c₂ j : K) * ∑ g : G, χ i g⁻¹ * χ j g := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [map_natCast]
      change (Fintype.card G : K)⁻¹ *
        (∑ g : G, ((c₁ i : K) * χ i g⁻¹) * ((c₂ j : K) * χ j g)) = _
      rw [hs]
      ring
    rw [hmul, hortho i j]
    split_ifs
    · ring
    · ring
  simp_rw [hterm]
  simp
/-- Virtual norm identity `⟨Θ, Θ⟩_G = ∑_i c_i²` for `Θ = virtualCombo χ c`. -/
theorem virtual_norm_eq_sum_sq {G K : Type*} [Group G] [Fintype G] [Field K] [CharZero K] {r : ℕ}
    {χ : Fin r → G → K} (hortho : IsOrthonormal G χ) (c : Fin r → ℤ) : charInner G (virtualCombo χ
    c) (virtualCombo χ c) = ((∑ i : Fin r, c i ^ 2 : ℤ) : K) := by
  rw [charInner_virtualCombo hortho c c, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    push_cast
    ring
/-- Integer sum-of-squares criterion: `∑_i c_i² = 1` iff one entry is `±1` and the rest vanish. -/
theorem int_sum_sq_eq_one_iff {r : ℕ} (c : Fin r → ℤ) : ∑ i : Fin r, c i ^ 2 = 1 ↔ ∃ i₀ : Fin r, (c
    i₀ = 1 ∨ c i₀ = -1) ∧ ∀ j : Fin r, j ≠ i₀ → c j = 0 := by
  constructor
  · intro hsum
    have hex : ∃ i₀ : Fin r, c i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hz : ∑ i : Fin r, c i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hall i, sq, mul_zero]
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos : 1 ≤ c i₀ ^ 2 := sq_pos_of_ne_zero hi₀
    have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ c j ^ 2) (Finset.mem_univ i₀)
    have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, c j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg (c j)
    refine ⟨i₀, sq_eq_one_iff.mp (by linarith), fun j hj ↦ ?_⟩
    have hle : c j ^ 2 ≤ ∑ k ∈ Finset.univ.erase i₀, c k ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k))
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg (c j)))
  · rintro ⟨i₀, hi₀, hzero⟩
    have hrest : ∑ j ∈ Finset.univ.erase i₀, c j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hzero j (Finset.mem_erase.mp hj).1, sq, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrest, add_zero]
    rcases hi₀ with h1 | hm1
    · norm_num only [h1]
    · norm_num only [hm1]
/-- Virtual norm-one and positive-degree criterion pinning a unique irreducible character `χ i₀`. -/
theorem virtual_norm_one_irrep {G K : Type*} [Group G] [Fintype G] [Field K] [CharZero K] {r n : ℕ}
    {χ : Fin r → G → K} {d : Fin r → ℕ} {c : Fin r → ℤ} (hortho : IsOrthonormal G χ) (hd_pos : ∀ i
    : Fin r, 0 < d i) (hdeg : ∀ i : Fin r, χ i 1 = (d i : K)) (hnorm : charInner G (virtualCombo χ
    c) (virtualCombo χ c) = 1) (heval : virtualCombo χ c 1 = (n : K)) (hn : 0 < n) : ∃ i₀ : Fin r,
    c i₀ = 1 ∧ (∀ j : Fin r, j ≠ i₀ → c j = 0) ∧ virtualCombo χ c = χ i₀ ∧ d i₀ = n := by
  have hsq_cast : ((∑ i : Fin r, c i ^ 2 : ℤ) : K) = (1 : ℤ) := by
    rw [← virtual_norm_eq_sum_sq hortho c, hnorm, Int.cast_one]
  obtain ⟨i₀, hsign, hzero⟩ := (int_sum_sq_eq_one_iff c).mp (Int.cast_injective hsq_cast)
  have hcombo_eq : ∀ g : G, virtualCombo χ c g = (c i₀ : K) * χ i₀ g := fun g ↦ by
    rw [virtualCombo_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hzero j (Finset.mem_erase.mp hj).1, Int.cast_zero, zero_mul], add_zero]
  have hdeg_cast : ((c i₀ * (d i₀ : ℤ) : ℤ) : K) = ((n : ℤ) : K) := by
    push_cast
    rw [← hdeg i₀, ← hcombo_eq 1, heval]
  have hdeg_int : c i₀ * (d i₀ : ℤ) = (n : ℤ) := Int.cast_injective hdeg_cast
  have hci0 : c i₀ = 1 := by
    rcases hsign with h1 | hm1
    · exact h1
    · exfalso
      rw [hm1] at hdeg_int
      have hd0 : (0 : ℤ) < (d i₀ : ℤ) := Int.natCast_pos.mpr (hd_pos i₀)
      have hn0 : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
      linarith
  have hdn : d i₀ = n := Int.ofNat.inj (by rwa [hci0, one_mul] at hdeg_int)
  refine ⟨i₀, hci0, hzero, funext fun g ↦ ?_, hdn⟩
  rw [hcombo_eq g, hci0, Int.cast_one, one_mul]
/-- Uniqueness of the irreducible constituent `i₀` in an orthonormal family `χ`. -/
theorem virtual_norm_one_unique {G K : Type*} [Group G] [Fintype G] [Field K] [CharZero K] {r : ℕ}
    {χ : Fin r → G → K} (hortho : IsOrthonormal G χ) {Θ : G → K} {i₁ i₂ : Fin r} (h₁ : Θ = χ i₁)
    (h₂ : Θ = χ i₂) : i₁ = i₂ := by
  have heq : charInner G (χ i₁) (χ i₁) = charInner G (χ i₁) (χ i₂) := by rw [← h₁, ← h₂]
  rw [hortho i₁ i₁, hortho i₁ i₂] at heq
  by_contra hne
  simp [hne] at heq
/-- Complete rational irreducible character table `1, ε, χ_refl` of `Equiv.Perm (Fin 3)`. -/
noncomputable def s3Irrep : Fin 3 → Equiv.Perm (Fin 3) → ℚ
  | 0 => trivialChar (Equiv.Perm (Fin 3)) ℚ
  | 1 => s3SignChar ℚ
  | 2 => repChar (s3ReflRep ℚ)
private theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
/-- `s3Irrep` forms an orthonormal character family on `Equiv.Perm (Fin 3)` over `ℚ`. -/
theorem isOrthonormal_s3Irrep : IsOrthonormal (Equiv.Perm (Fin 3)) s3Irrep := by
  have hcG : (Fintype.card (Equiv.Perm (Fin 3)) : ℚ) = 6 := by
    norm_num only [← Nat.card_eq_fintype_card, card_perm_fin3]
  obtain ⟨hr1, hrsw, hrcyc⟩ := repChar_s3Refl_basic ℚ
  have hr2 : repChar (s3ReflRep ℚ) (s3Enum 2) = 0 := by
    rw [← (by decide : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 *
      (Equiv.swap 0 2)⁻¹ = s3Enum 2), isClassFun_repChar, hrsw]
  have hr3 : repChar (s3ReflRep ℚ) (s3Enum 3) = 0 := by
    rw [← (by decide : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 *
      (Equiv.swap 1 2)⁻¹ = s3Enum 3), isClassFun_repChar, hrsw]
  have hr5 : repChar (s3ReflRep ℚ) (s3Enum 5) = -1 := by
    rw [← (by decide : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) *
      (Equiv.swap 0 1)⁻¹ = s3Enum 5), isClassFun_repChar, hrcyc]
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ :
      s3SignChar ℚ 1 = 1 ∧ s3SignChar ℚ (Equiv.swap 0 1) = -1 ∧ s3SignChar ℚ (s3Enum 2) = -1 ∧
        s3SignChar ℚ (s3Enum 3) = -1 ∧ s3SignChar ℚ (Equiv.swap 0 1 * Equiv.swap 1 2) = 1 ∧
        s3SignChar ℚ (s3Enum 5) = 1 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hpair : ∀ f g : Equiv.Perm (Fin 3) → ℚ, charInner (Equiv.Perm (Fin 3)) f g =
      6⁻¹ * (f 1 * g 1 + f (Equiv.swap 0 1) * g (Equiv.swap 0 1) + f (s3Enum 2) * g (s3Enum 2) +
        f (s3Enum 3) * g (s3Enum 3) + f (s3Enum 5) * g (Equiv.swap 0 1 * Equiv.swap 1 2) +
        f (Equiv.swap 0 1 * Equiv.swap 1 2) * g (s3Enum 5)) := fun f g ↦ by
    unfold charInner
    rw [map_natCast, hcG, sum_perm_fin3, Fin.sum_univ_six, (by decide : (s3Enum 0)⁻¹ = 1),
      (by decide : (s3Enum 1)⁻¹ = Equiv.swap 0 1), (by decide : (s3Enum 2)⁻¹ = s3Enum 2),
      (by decide : (s3Enum 3)⁻¹ = s3Enum 3), (by decide : (s3Enum 4)⁻¹ = s3Enum 5),
      (by decide : (s3Enum 5)⁻¹ = Equiv.swap 0 1 * Equiv.swap 1 2)]
    rfl
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)
  · norm_num only [hpair, s3Irrep, trivialChar, ite_true]
  · norm_num only [hpair, s3Irrep, trivialChar, hs0, hs1, hs2, hs3, hs4, hs5,
      (by decide : ((0 : Fin 3) = 1) = False), ite_false]
  · norm_num only [hpair, s3Irrep, trivialChar, hr1, hrsw, hr2, hr3, hrcyc, hr5,
      (by decide : ((0 : Fin 3) = 2) = False), ite_false]
  · norm_num only [hpair, s3Irrep, trivialChar, hs0, hs1, hs2, hs3, hs4, hs5,
      (by decide : ((1 : Fin 3) = 0) = False), ite_false]
  · norm_num only [hpair, s3Irrep, hs0, hs1, hs2, hs3, hs4, hs5, ite_true]
  · norm_num only [hpair, s3Irrep, hs0, hs1, hs2, hs3, hs4, hs5, hr1, hrsw, hr2, hr3, hrcyc, hr5,
      (by decide : ((1 : Fin 3) = 2) = False), ite_false]
  · norm_num only [hpair, s3Irrep, trivialChar, hr1, hrsw, hr2, hr3, hrcyc, hr5,
      (by decide : ((2 : Fin 3) = 0) = False), ite_false]
  · norm_num only [hpair, s3Irrep, hs0, hs1, hs2, hs3, hs4, hs5, hr1, hrsw, hr2, hr3, hrcyc, hr5,
      (by decide : ((2 : Fin 3) = 1) = False), ite_false]
  · norm_num only [hpair, s3Irrep, hr1, hrsw, hr2, hr3, hrcyc, hr5, ite_true]
/-- Virtual character `-χ_refl` on `Equiv.Perm (Fin 3)` with norm `1` and negative degree `-2`. -/
noncomputable def negReflCombo : Equiv.Perm (Fin 3) → ℚ := virtualCombo s3Irrep ![0, 0, -1]
/-- Sharpness of `Θ(1) > 0`: `negReflCombo` has norm `1`, degree `-2`, and equals no `s3Irrep i`. -/
theorem sharpness_neg_degree : charInner (Equiv.Perm (Fin 3)) negReflCombo negReflCombo = 1 ∧
    negReflCombo 1 = -2 ∧ ∀ i : Fin 3, negReflCombo ≠ s3Irrep i := by
  have hev : negReflCombo 1 = -2 := by
    simp [negReflCombo, virtualCombo, Fin.sum_univ_three, s3Irrep]
  have hn : charInner (Equiv.Perm (Fin 3)) negReflCombo negReflCombo = 1 := by
    rw [negReflCombo, virtual_norm_eq_sum_sq isOrthonormal_s3Irrep, Fin.sum_univ_three]
    decide
  refine ⟨hn, hev, forall_fin3 (fun hi ↦ ?_) (fun hi ↦ ?_) (fun hi ↦ ?_)⟩
  · have hv := hev.symm.trans (congrFun hi 1)
    norm_num only [s3Irrep, trivialChar] at hv
  · have hv := hev.symm.trans (congrFun hi 1)
    norm_num only [s3Irrep, s3SignChar, map_one, Units.val_one, Int.cast_one] at hv
  · have hv := hev.symm.trans (congrFun hi 1)
    norm_num only [s3Irrep, repChar_one] at hv
/-- Virtual difference `χ_refl - 1_{S₃}` with positive degree `1` and virtual norm `2`. -/
noncomputable def diffIrrepCombo : Equiv.Perm (Fin 3) → ℚ := virtualCombo s3Irrep ![-1, 0, 1]
/-- Sharpness of `⟨Θ, Θ⟩ = 1`: `diffIrrepCombo` has degree `1`, norm `2`, and is no `s3Irrep i`. -/
theorem sharpness_norm_two : charInner (Equiv.Perm (Fin 3)) diffIrrepCombo diffIrrepCombo = 2 ∧
    diffIrrepCombo 1 = 1 ∧ ∀ i : Fin 3, diffIrrepCombo ≠ s3Irrep i := by
  have hev1 : diffIrrepCombo 1 = 1 := by
    simp [diffIrrepCombo, virtualCombo, Fin.sum_univ_three, s3Irrep, trivialChar]
    norm_num
  obtain ⟨_, _, hcyc⟩ := repChar_s3Refl_basic ℚ
  have hevc : diffIrrepCombo (Equiv.swap 0 1 * Equiv.swap 1 2) = -2 := by
    rw [diffIrrepCombo, virtualCombo_apply, Fin.sum_univ_three]
    change ((-1 : ℤ) : ℚ) * 1 + (0 : ℤ) * _ + (1 : ℤ) * repChar (s3ReflRep ℚ) _ = -2
    norm_num only [hcyc, zero_mul]
  have hn : charInner (Equiv.Perm (Fin 3)) diffIrrepCombo diffIrrepCombo = 2 := by
    rw [diffIrrepCombo, virtual_norm_eq_sum_sq isOrthonormal_s3Irrep, Fin.sum_univ_three]
    decide
  refine ⟨hn, hev1, forall_fin3 (fun hi ↦ ?_) (fun hi ↦ ?_) (fun hi ↦ ?_)⟩
  · have hv := hevc.symm.trans (congrFun hi (Equiv.swap 0 1 * Equiv.swap 1 2))
    norm_num only [s3Irrep, trivialChar] at hv
  · have hv := hevc.symm.trans (congrFun hi (Equiv.swap 0 1 * Equiv.swap 1 2))
    have hs : s3SignChar ℚ (Equiv.swap 0 1 * Equiv.swap 1 2) = 1 := by decide
    norm_num only [s3Irrep, hs] at hv
  · have hv := hev1.symm.trans (congrFun hi 1)
    norm_num only [s3Irrep, repChar_one] at hv

/-! ### 4. Solvable CM Patching and Frobenius Polynomial Uniqueness -/
/-- Virtual norm-zero uniqueness: norm `0` of `Θ₁ - Θ₂` forces `c₁ = c₂` and character equality. -/
theorem virtual_eq_of_diff_norm {G K : Type*} [Group G] [Fintype G] [Field K] [CharZero K] {r : ℕ}
    {χ : Fin r → G → K} (hortho : IsOrthonormal G χ) {c₁ c₂ : Fin r → ℤ} (hzero : charInner G (fun
    g ↦ virtualCombo χ c₁ g - virtualCombo χ c₂ g) (fun g ↦ virtualCombo χ c₁ g - virtualCombo χ c₂
    g) = 0) : c₁ = c₂ ∧ virtualCombo χ c₁ = virtualCombo χ c₂ := by
  have hsub_eq : (fun g ↦ virtualCombo χ c₁ g - virtualCombo χ c₂ g) =
      virtualCombo χ (fun i ↦ c₁ i - c₂ i) := funext fun _ ↦ by
    simp only [virtualCombo_apply, ← Finset.sum_sub_distrib, Int.cast_sub, sub_mul]
  rw [hsub_eq, virtual_norm_eq_sum_sq hortho] at hzero
  have hsum0 : ∑ i : Fin r, (c₁ i - c₂ i) ^ 2 = 0 :=
    Int.cast_injective (hzero.trans Int.cast_zero.symm)
  have hc : c₁ = c₂ := funext fun i ↦ by
    have hle : (c₁ i - c₂ i) ^ 2 ≤ ∑ j : Fin r, (c₁ j - c₂ j) ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ (c₁ j - c₂ j) ^ 2)
        (fun j _ ↦ sq_nonneg (c₁ j - c₂ j)) (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hsum0) (sq_nonneg _)))
  exact ⟨hc, hc ▸ rfl⟩
/-- Chebotarev conjugacy density: class functions agreeing on a conjugacy-dense `S` are equal. -/
theorem classFun_eq_of_frob_dense {G K : Type*} [Group G] {S : Set G}
    (hdense : ∀ g : G, ∃ x : G, x * g * x⁻¹ ∈ S) {Θ₁ Θ₂ : G → K}
    (h₁ : IsClassFun G K Θ₁) (h₂ : IsClassFun G K Θ₂) (hS : ∀ s ∈ S, Θ₁ s = Θ₂ s) :
    Θ₁ = Θ₂ := funext fun g ↦ by
  obtain ⟨x, hx⟩ := hdense g
  rw [← h₁ x g, hS _ hx, h₂ x g]
/-- Frobenius Euler polynomial `det(I_n - X · A) ∈ K[X]` of an `n × n` matrix `A`. -/
noncomputable def frobPoly {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Polynomial K :=
  Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
    (Polynomial.X : Polynomial K) • A.map (Polynomial.C : K →+* Polynomial K))
/-- Constant term evaluation `(frobPoly A).eval 0 = 1`. -/
theorem frobPoly_eval_zero {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : (frobPoly
    A).eval 0 = 1 := by
  unfold frobPoly
  let ev : Polynomial K →+* K := Polynomial.evalRingHom 0
  change ev (Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
    (Polynomial.X : Polynomial K) • A.map (Polynomial.C : K →+* Polynomial K))) = 1
  rw [RingHom.map_det]
  have hmat : ev.mapMatrix ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
      (Polynomial.X : Polynomial K) • A.map (Polynomial.C : K →+* Polynomial K)) = 1 := by
    ext i j
    by_cases hij : i = j
    · simp [ev, Matrix.one_apply, hij]
    · simp [ev, hij]
  rw [hmat, Matrix.det_one]
/-- Conjugation invariance `frobPoly (P A P⁻¹) = frobPoly A` for `P ∈ GL_n(K)`. -/
theorem frobPoly_conj_eq {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (P :
    Matrix.GeneralLinearGroup (Fin n) K) : frobPoly (P.1 * A * P⁻¹.1) = frobPoly A := by
  unfold frobPoly
  let C : K →+* Polynomial K := Polynomial.C
  let X : Polynomial K := Polynomial.X
  let Q : Matrix (Fin n) (Fin n) (Polynomial K) := P.1.map C
  let Qinv : Matrix (Fin n) (Fin n) (Polynomial K) := P⁻¹.1.map C
  let M : Matrix (Fin n) (Fin n) (Polynomial K) := 1 - X • A.map C
  have hQQ : Q * Qinv = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext i j
    simp [Matrix.one_apply]
  have hdetQ : Q.det * Qinv.det = 1 := by rw [← Matrix.det_mul, hQQ, Matrix.det_one]
  have hconj : (1 : Matrix (Fin n) (Fin n) (Polynomial K)) - X • (P.1 * A * P⁻¹.1).map C =
      Q * M * Qinv := by
    simp only [M, Q, Qinv, Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hQQ]
  change ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) - X • (P.1 * A * P⁻¹.1).map C).det = M.det
  rw [hconj, Matrix.det_mul, Matrix.det_mul]
  calc
    Q.det * M.det * Qinv.det = (Q.det * Qinv.det) * M.det := by ring
    _ = M.det := by rw [hdetQ, one_mul]
/-- Newton `2 × 2` determinant-from-traces identity `det A = 2⁻¹ · ((tr A)² - tr(A²))`. -/
theorem det_fin2_eq_trace_sq {K : Type*} [Field K] [CharZero K] (A : Matrix (Fin 2) (Fin 2) K) :
    Matrix.det A = (2 : K)⁻¹ * (Matrix.trace A ^ 2 - Matrix.trace (A * A)) := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  rw [Matrix.det_fin_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [h2]
  ring
/-- Explicit `2 × 2` expansion `frobPoly A = 1 - tr(A) X + det(A) X²`. -/
theorem frobPoly_fin2_eq {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) : frobPoly A = 1 -
    Polynomial.C (Matrix.trace A) * Polynomial.X + Polynomial.C (Matrix.det A) * Polynomial.X ^ 2
    := by
  unfold frobPoly
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    Matrix.smul_apply, Matrix.map_apply, Matrix.trace, Fin.sum_univ_two,
    Matrix.diag_apply, map_sub, map_add, map_mul]
  ring
/-- Rank-`2` Frobenius polynomial uniqueness from character equality `repChar ρ₁ = repChar ρ₂`. -/
theorem frobPoly_eq_of_repChar2 {G K : Type*} [Group G] [Field K] [CharZero K] {ρ₁ ρ₂ : G →*
    Matrix.GeneralLinearGroup (Fin 2) K} (htr : repChar ρ₁ = repChar ρ₂) (g : G) : Matrix.det (ρ₁
    g).1 = Matrix.det (ρ₂ g).1 ∧ frobPoly (ρ₁ g).1 = frobPoly (ρ₂ g).1 := by
  have hg1 : Matrix.trace (ρ₁ g).1 = Matrix.trace (ρ₂ g).1 := congrFun htr g
  have hg2 : Matrix.trace ((ρ₁ g).1 * (ρ₁ g).1) = Matrix.trace ((ρ₂ g).1 * (ρ₂ g).1) := by
    simpa only [repChar_apply, map_mul, Units.val_mul] using congrFun htr (g * g)
  have hdet : Matrix.det (ρ₁ g).1 = Matrix.det (ρ₂ g).1 := by
    rw [det_fin2_eq_trace_sq, det_fin2_eq_trace_sq, hg1, hg2]
  exact ⟨hdet, by rw [frobPoly_fin2_eq, frobPoly_fin2_eq, hg1, hdet]⟩
/-- Brauer-CM descent and norm-one patching pinning a unique `χ i₀` matching each `ρ_loc j`. -/
theorem brauer_cm_descent_patch {G K : Type*} [Group G] [Fintype G] [Field K]
    [CharZero K] {s r n : ℕ} (H : Fin s → Subgroup G) (m : Fin s → ℤ) (ψ : (j : Fin s) → H j → K)
    (hone : ∀ g : G, (1 : K) = ∑ j : Fin s, (m j : K) * inducedChar (H j) (ψ j) g) (ρ_loc : (j :
    Fin s) → H j →* Matrix.GeneralLinearGroup (Fin n) K) {χ : Fin r → G → K} {d : Fin r → ℕ} {c :
    Fin r → ℤ} (hortho : IsOrthonormal G χ) (hχ_cf : ∀ i : Fin r, IsClassFun G K (χ i)) (hd_pos : ∀
    i : Fin r, 0 < d i) (hdeg : ∀ i : Fin r, χ i 1 = (d i : K)) (hcompat : ∀ (j : Fin s) (h : H j),
    repChar (ρ_loc j) h = virtualCombo χ c h.1) (hnorm : charInner G (virtualCombo χ c)
    (virtualCombo χ c) = 1) (hn : 0 < n) : ∃ i₀ : Fin r, c i₀ = 1 ∧ virtualCombo χ c = χ i₀ ∧ d i₀
    = n ∧ ∀ j : Fin s, resChar (H j) (χ i₀) = repChar (ρ_loc j) := by
  have heval1 : virtualCombo χ c 1 = (n : K) := by
    rw [brauer_trace_recovery H m ψ hone (isClassFun_virtualCombo hχ_cf c) 1]
    have hpull : ∀ j : Fin s, inducedChar (H j) (fun h ↦ virtualCombo χ c h.1 * ψ j h) 1 =
        (n : K) * inducedChar (H j) (ψ j) 1 := fun j ↦ by
      rw [inducedChar_one, inducedChar_one, ← hcompat j 1, repChar_one]
      ring
    simp_rw [hpull]
    calc
      ∑ j : Fin s, (m j : K) * ((n : K) * inducedChar (H j) (ψ j) 1) =
          (n : K) * ∑ j : Fin s, (m j : K) * inducedChar (H j) (ψ j) 1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (n : K) := by rw [← hone 1, mul_one]
  obtain ⟨i₀, hc1, _, hΘ_eq, hdn⟩ := virtual_norm_one_irrep hortho hd_pos hdeg hnorm heval1 hn
  refine ⟨i₀, hc1, hΘ_eq, hdn, fun j ↦ funext fun h ↦ ?_⟩
  rw [resChar_apply, ← hΘ_eq, hcompat j h]
/-- Biquadratic CM patching: `ε₁.ker`, `ε₂.ker`, `(ε₁ * ε₂).ker` cover `G` and pin `frobPoly`. -/
theorem biquadratic_cm_patching {G K : Type*} [Group G] [Field K] [CharZero K] (ε₁ ε₂ : G →* ℤˣ)
    {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 2) K} (h₁ : resChar ε₁.ker (repChar ρ₁) = resChar
    ε₁.ker (repChar ρ₂)) (h₂ : resChar ε₂.ker (repChar ρ₁) = resChar ε₂.ker (repChar ρ₂)) (h₃ :
    resChar (ε₁ * ε₂).ker (repChar ρ₁) = resChar (ε₁ * ε₂).ker (repChar ρ₂)) : (∀ g : G, g ∈ ε₁.ker
    ∨ g ∈ ε₂.ker ∨ g ∈ (ε₁ * ε₂).ker) ∧ repChar ρ₁ = repChar ρ₂ ∧ ∀ g : G, frobPoly (ρ₁ g).1 =
    frobPoly (ρ₂ g).1 := by
  have hcov : ∀ g : G, g ∈ ε₁.ker ∨ g ∈ ε₂.ker ∨ g ∈ (ε₁ * ε₂).ker := fun g ↦ by
    rcases Int.units_eq_one_or (ε₁ g) with he1 | he1
    · exact Or.inl he1
    · rcases Int.units_eq_one_or (ε₂ g) with he2 | he2
      · exact Or.inr (Or.inl he2)
      · refine Or.inr (Or.inr ?_)
        change ε₁ g * ε₂ g = 1
        rw [he1, he2]
        decide
  have hrep : repChar ρ₁ = repChar ρ₂ := funext fun g ↦ by
    rcases hcov g with hg1 | hg2 | hg3
    · exact congrFun h₁ ⟨g, hg1⟩
    · exact congrFun h₂ ⟨g, hg2⟩
    · exact congrFun h₃ ⟨g, hg3⟩
  exact ⟨hcov, hrep, fun g ↦ (frobPoly_eq_of_repChar2 hrep g).2⟩
/-- First non-diagonal `2`-dimensional representation on `DihedralGroup 4` (`1 ⊕ ε_diag`). -/
def d4PatchOne : DihedralGroup 4 →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  dihedralLift
    ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]],
      by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
    ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]],
      by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
    (Units.ext (by simp [pow_succ, Matrix.one_fin_two])) (Units.ext (by simp [Matrix.one_fin_two]))
    rfl
/-- Second non-diagonal `GL_2(ℚ)` action on `DihedralGroup 4` matching `d4PatchOne` on `C₄, V₁`. -/
def d4PatchTwo : DihedralGroup 4 →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  dihedralLift
    ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]],
      by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
    ⟨Matrix.of ![![0, -1], ![-1, 0]], Matrix.of ![![0, -1], ![-1, 0]],
      by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
    (Units.ext (by simp [pow_succ, Matrix.one_fin_two])) (Units.ext (by simp [Matrix.one_fin_two]))
    (Units.ext (by simp))
/-- Sharpness of biquadratic patching: `d4PatchOne` and `d4PatchTwo` match on `C₄, V₁` not `V₂`. -/
theorem sharpness_two_quad_cm : resChar d4RotSub (repChar d4PatchOne) = resChar d4RotSub (repChar
    d4PatchTwo) ∧ resChar d4KleinOne (repChar d4PatchOne) = resChar d4KleinOne (repChar d4PatchTwo)
    ∧ repChar d4PatchOne (DihedralGroup.sr 1) ≠ repChar d4PatchTwo (DihedralGroup.sr 1) ∧ frobPoly
    (d4PatchOne (DihedralGroup.sr 1)).1 ≠ frobPoly (d4PatchTwo (DihedralGroup.sr 1)).1 := by
  let P : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![1, 0]]
  let N : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, -1], ![-1, 0]]
  have htr1 : Matrix.trace (d4PatchOne (DihedralGroup.sr 1)).1 = 2 := by
    change (P * P ^ (1 : ℕ)).trace = 2
    simp [P, Matrix.trace]
    norm_num
  have htr2 : Matrix.trace (d4PatchTwo (DihedralGroup.sr 1)).1 = -2 := by
    change (N * P ^ (1 : ℕ)).trace = -2
    simp [P, N, Matrix.trace]
    norm_num
  refine ⟨?_, ?_, by norm_num only [repChar_apply, htr1, htr2], fun hpoly ↦ ?_⟩
  · ext ⟨g, hg⟩
    rcases g with i | i
    · exact congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ Matrix.trace u.1) rfl
    · change (-1 : ℤˣ) * 1 ^ i.val = 1 at hg
      rw [one_pow, mul_one] at hg
      exact absurd hg (by decide)
  · ext ⟨g, hg⟩
    rcases g with i | i
    · exact congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ Matrix.trace u.1) rfl
    · fin_cases i
      · change (P * P ^ (0 : ℕ)).trace = (N * P ^ (0 : ℕ)).trace
        simp [P, N, Matrix.trace]
      · exact absurd (show d4RotSign (.sr 1) = 1 from hg) (by decide)
      · change (P * P ^ (2 : ℕ)).trace = (N * P ^ (2 : ℕ)).trace
        simp [P, N, pow_succ, Matrix.trace]
      · exact absurd (show d4RotSign (.sr 3) = 1 from hg) (by decide)
  · have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hpoly
    rw [frobPoly_fin2_eq, frobPoly_fin2_eq] at hcoeff
    norm_num [htr1, htr2] at hcoeff
    simp only [Polynomial.coeff_one] at hcoeff
    norm_num at hcoeff

end NumberTheory.GaloisRepresentations.BrauerVirtualDescent

end
