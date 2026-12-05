/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Fin.VecNotation
public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.MinusculeSatakeTransform
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-! # Explicit Split-Place Unramified $\mathrm{GL}_n$ Doubling Local Zeta Evaluation
Over a non-archimedean local field $F$ with residue cardinality $q = \#\mathcal{k}_F$ and
$K_F = \mathrm{GL}_n(\mathcal{O}_F)$, this module establishes
$Z_v(s, \Phi_\alpha, f_s^\circ) = L_v(s + \tfrac{1}{2}, \pi_v \times \chi_v) / d_n(s, \chi_v)$
(Piatetski-Shapiro--Rallis 1987, J.-S. Li 1992, S. Yamana 2014). -/

noncomputable section
public section
open Finset Matrix ValuativeRel IsNonarchimedeanLocalField Matrix.GeneralLinearGroup TauCeti
open Multiplicative (toAdd ofAdd)
open TauCeti.UpperTriangularGroup (diag diag_apply_val)
open scoped BigOperators Pointwise HeckeCosetModule WithZero
namespace PaperLib.SiegelWeil

local notation "K[" F ", " n "]" => integralSubgroup (Fin n) (𝒪[F] : Subring F)
local notation "Q[" F ", " n "]" => GL (Fin n) F ⧸ K[F, n]
local notation "B[" F ", " n "]" => upperTriangularGroup (Fin n) F
local notation "M𝒪[" F ", " n "]" => integralMatrixSubring F n
local notation "qF[" F "]" => Nat.card 𝓀[F]
private abbrev iL {n : ℕ} (i : Fin n) : Fin (n + n) := finSumFinEquiv (Sum.inl i)

private abbrev iR {n : ℕ} (i : Fin n) : Fin (n + n) := finSumFinEquiv (Sum.inr i)

private lemma mem_B {F : Type*} [Field F] {n : ℕ} {b : GL (Fin n) F} :
    b ∈ B[F, n] ↔ ∀ ⦃i j : Fin n⦄, j < i → b.val i j = 0 := UpperTriangularGroup.mem_iff

private lemma out_rel_mem {G : Type*} [Group G] {H : Subgroup G} {a : G} {q : G ⧸ H}
    (h : QuotientGroup.mk (s := H) a = q) : a⁻¹ * q.out ∈ H :=
  QuotientGroup.leftRel_apply.mp (Quotient.exact' (h.trans (QuotientGroup.out_eq' q).symm))

private lemma out_smul_rel {G : Type*} [Group G] {H : Subgroup G} (a : G) (q : G ⧸ H) :
    (a * q.out)⁻¹ * (a • q).out ∈ H :=
  out_rel_mem (by change a • QuotientGroup.mk q.out = a • q; rw [QuotientGroup.out_eq' q])

private lemma summable_hasSum_of_ite {α β : Type*} [NormedAddCommGroup β] {P : α → Prop}
    [DecidablePred P] {g : α → β} {S : β} (h : Summable fun x : {a // P a} ↦ ‖g x.1‖)
    (hs : HasSum (fun x : {a // P a} ↦ g x.1) S) :
    Summable (fun a ↦ ‖if P a then g a else 0‖) ∧ HasSum (fun a ↦ if P a then g a else 0) S := by
  have hz (a : α) (ha : a ∉ Set.range (Subtype.val : {a // P a} → α)) :
      (if P a then g a else 0) = 0 := ite_eq_right fun hp ↦ absurd ⟨⟨a, hp⟩, rfl⟩ ha
  exact ⟨(Subtype.val_injective.summable_iff fun a ha ↦ by rw [hz a ha, norm_zero]).mp
      (h.congr fun x ↦ by simp only [Function.comp_apply, x.2, ↓reduceIte]),
    (Subtype.val_injective.hasSum_iff hz).mp
      (hs.congr_fun fun x ↦ by simp only [Function.comp_apply, x.2, ↓reduceIte])⟩

private lemma tsum_ite_eq {α β : Type*} [AddCommMonoid β] [TopologicalSpace β] {P : α → Prop}
    [DecidablePred P] (g : α → β) :
    (∑' a : α, if P a then g a else 0) = ∑' x : {a // P a}, g x.1 := by
  rw [← Subtype.val_injective.tsum_eq (f := fun a ↦ if P a then g a else 0)
    (fun a ha ↦ ⟨⟨a, by_contra fun hp ↦ ha (ite_eq_right fun h ↦ absurd h hp)⟩, rfl⟩)]
  exact tsum_congr fun x ↦ by simp only [x.2, ↓reduceIte]
section EulerFactors
/-- Local standard $\mathrm{GL}_n$ Euler factor $\prod_i (1 - \alpha_i \chi q^{-s})^{-1}$. -/
@[expose] def splitDoublingGLStandardLFactor {n : ℕ} (q : ℕ) (α : Fin n → ℂ) (χ s : ℂ) : ℂ :=
  ∏ i : Fin n, (1 - α i * χ * (q : ℂ) ^ (-s))⁻¹

/-- Split base-change Euler factor $L_v(s, \alpha, \chi_1) L_v(s, \alpha^{-1}, \chi_2)$. -/
@[expose] def splitDoublingGLCombinedLFactor {n : ℕ} (q : ℕ) (α : Fin n → ℂˣ) (χ₁ χ₂ s : ℂ) : ℂ :=
  splitDoublingGLStandardLFactor q (fun i ↦ (α i : ℂ)) χ₁ s *
    splitDoublingGLStandardLFactor q (fun i ↦ ((α i)⁻¹ : ℂ)) χ₂ s

/-- Split Siegel normalizing product $\prod_{j < n} (1 - \chi_1 \chi_2 q^{-(2s+j+1)})^{-1}$. -/
@[expose] def splitDoublingGLNormFactor (q n : ℕ) (χ₁ χ₂ s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - χ₁ * χ₂ * (q : ℂ) ^ (-(2 * s + (j : ℂ) + 1)))⁻¹

private lemma norm_qpow_neg {q : ℕ} (hq : 1 ≤ q) (z : ℂ) :
    ‖(q : ℂ) ^ (-z)‖ = (q : ℝ) ^ (-z.re) := by
  rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (by omega))]; simp

private lemma prod_cpow {α : Type*} (s : Finset α) {x : ℂ} (hx : x ≠ 0) (f : α → ℂ) :
    (∏ i ∈ s, x ^ f i) = x ^ ∑ i ∈ s, f i := by
  classical induction s using Finset.induction with
  | empty => simp | insert _ _ h ih => rw [prod_insert h, sum_insert h, ih, Complex.cpow_add _ _ hx]

private lemma prod_zpow {α : Type*} (s : Finset α) {x : ℂ} (hx : x ≠ 0) (f : α → ℤ) :
    (∏ i ∈ s, x ^ f i) = x ^ ∑ i ∈ s, f i := by
  classical induction s using Finset.induction with
  | empty => simp | insert _ _ h ih => rw [prod_insert h, sum_insert h, ih, zpow_add₀ hx]

private lemma cpow_mul_nat {x : ℂ} (hx : x ≠ 0) (z : ℂ) (k : ℕ) :
    x ^ (z * (k : ℂ)) = (x ^ z) ^ k := by
  induction k with
  | zero => simp
  | succ _ ih => rw [Nat.cast_succ, mul_add, mul_one, Complex.cpow_add _ _ hx, ih, pow_succ]

/-- Convergence of both factors of `L_v(s + 1/2, π_v × χ_v)` implies contraction of `d_n`. -/
theorem norm_factor_contraction_of_Lfactor_conv {n q : ℕ} (hq : 1 ≤ q) (α : Fin n → ℂˣ)
    (χ₁ χ₂ s : ℂ) (hconv₁ : ∀ i : Fin n, ‖(α i : ℂ) * χ₁‖ * (q : ℝ) ^ (-(s.re + 1 / 2)) < 1)
    (hconv₂ : ∀ i : Fin n, ‖((α i)⁻¹ : ℂ) * χ₂‖ * (q : ℝ) ^ (-(s.re + 1 / 2)) < 1)
    {j : ℕ} (hj : j ∈ Finset.range n) :
    ‖χ₁ * χ₂‖ * (q : ℝ) ^ (-(2 * s.re + (j : ℝ) + 1)) < 1 := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (by rintro rfl; simp at hj)⟩
  have hprod := mul_lt_mul'' (hconv₁ i₀) (hconv₂ i₀) (by positivity) (by positivity)
  have hcancel : ‖(α i₀ : ℂ) * χ₁‖ * ‖((α i₀)⁻¹ : ℂ) * χ₂‖ = ‖χ₁ * χ₂‖ := by
    rw [← norm_mul]; congr 1
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (α i₀).ne_zero, one_mul]
  have hrpow : (q : ℝ) ^ (-(s.re + 1 / 2)) * (q : ℝ) ^ (-(s.re + 1 / 2)) =
      (q : ℝ) ^ (-(2 * s.re + 1)) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega))]; congr 1; ring
  have hbase : ‖χ₁ * χ₂‖ * (q : ℝ) ^ (-(2 * s.re + 1)) < 1 := by rw [← hcancel, ← hrpow]; linarith
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
    (by linarith [Nat.cast_nonneg (α := ℝ) j])) (norm_nonneg _)).trans_lt hbase

/-- Non-vanishing of `splitDoublingGLNormFactor` whenever each factor contracts. -/
theorem splitDoublingGLNormFactor_ne_zero {q n : ℕ} (hq : 1 ≤ q) (χ₁ χ₂ s : ℂ)
    (hconv : ∀ j ∈ Finset.range n, ‖χ₁ * χ₂‖ * (q : ℝ) ^ (-(2 * s.re + (j : ℝ) + 1)) < 1) :
    splitDoublingGLNormFactor q n χ₁ χ₂ s ≠ 0 :=
  prod_ne_zero_iff.mpr fun j hj ↦ inv_ne_zero fun h0 ↦ by
    have hlt : ‖χ₁ * χ₂ * (q : ℂ) ^ (-(2 * s + (j : ℂ) + 1))‖ < 1 := by
      rw [norm_mul, norm_qpow_neg hq]; simpa [Complex.add_re, Complex.mul_re] using hconv j hj
    rw [← sub_eq_zero.mp h0, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Exact multi-index geometric series identity over `Fin n → ℕ`. -/
theorem hasSum_fin_nat_prod_pow {n : ℕ} (c : Fin n → ℂ) (hc : ∀ i : Fin n, ‖c i‖ < 1) :
    Summable (fun a : Fin n → ℕ ↦ ‖∏ i : Fin n, c i ^ a i‖) ∧
      HasSum (fun a : Fin n → ℕ ↦ ∏ i : Fin n, c i ^ a i) (∏ i : Fin n, (1 - c i)⁻¹) := by
  induction n with
  | zero => exact ⟨(hasSum_fintype _).summable, by
      simpa only [univ_eq_empty, prod_empty, sum_const, card_univ, Fintype.card_unique, one_nsmul]
        using hasSum_fintype (fun a : Fin 0 → ℕ ↦ ∏ i : Fin 0, c i ^ a i)⟩
  | succ n ih =>
    obtain ⟨hnorm', hsum'⟩ := ih (Fin.tail c) (fun i ↦ hc i.succ)
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      ⟨fun a ↦ (a 0, Fin.tail a), fun p ↦ Fin.cons (α := fun _ ↦ ℕ) p.1 p.2,
        Fin.cons_self_tail, fun _ ↦ Prod.ext (by simp) (by ext i; simp)⟩
    have h0 : Summable (fun k : ℕ ↦ ‖c 0 ^ k‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hc 0)
    have hpn := Summable.mul_of_nonneg h0 hnorm' (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hps := Summable.of_norm (hpn.congr fun p : ℕ × (Fin n → ℕ) ↦ (norm_mul _ _).symm)
    have hpS : HasSum (fun p : ℕ × (Fin n → ℕ) ↦ c 0 ^ p.1 * ∏ i, Fin.tail c i ^ p.2 i)
        ((1 - c 0)⁻¹ * ∏ i, (1 - Fin.tail c i)⁻¹) := by
      rw [hps.hasSum_iff, hps.tsum_prod' (fun k ↦ (hsum'.mul_left (c 0 ^ k)).summable)]
      simp_rw [(hsum'.mul_left _).tsum_eq]
      exact ((hasSum_geometric_of_norm_lt_one (hc 0)).mul_right _).tsum_eq
    have heq (a : Fin (n + 1) → ℕ) :
        (∏ i, c i ^ a i) = c 0 ^ (e a).1 * ∏ i, Fin.tail c i ^ (e a).2 i := Fin.prod_univ_succ _
    exact ⟨(e.summable_iff.mpr hpn).congr fun a ↦ by
        change ‖c 0 ^ (e a).1‖ * ‖∏ i, Fin.tail c i ^ (e a).2 i‖ = _; rw [heq a, norm_mul],
      by rw [Fin.prod_univ_succ]; exact (e.hasSum_iff.mpr hpS).congr_fun heq⟩
end EulerFactors
section SplitDoublingGeometry
variable (F : Type*)
/-- Canonical $2n \times 2n$ block matrix reindexed onto `Fin (n + n)` via `finSumFinEquiv`. -/
@[expose] def blockMatGL {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin (n + n)) (Fin (n + n)) F :=
  (Matrix.fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv
variable [Field F]
private lemma blockMatGL_mul {n : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin n) (Fin n) F) :
    blockMatGL F A₁ B₁ C₁ D₁ * blockMatGL F A₂ B₂ C₂ D₂ =
      blockMatGL F (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  change (reindexAlgEquiv F F finSumFinEquiv) (fromBlocks A₁ B₁ C₁ D₁) *
      (reindexAlgEquiv F F finSumFinEquiv) (fromBlocks A₂ B₂ C₂ D₂) = _
  rw [← map_mul, fromBlocks_multiply]; rfl

private lemma blockMatGL_one {n : ℕ} : blockMatGL F (1 : Matrix (Fin n) (Fin n) F) 0 0 1 = 1 := by
  change (reindexAlgEquiv F F finSumFinEquiv) (fromBlocks 1 0 0 1) = 1; rw [fromBlocks_one, map_one]

/-- Split-place doubling embedding `ι₀(g₁, g₂) = [[g₁, 0], [g₂ - g₁, g₂]]`. -/
@[expose] def glDoublingEmbed (n : ℕ) : GL (Fin n) F × GL (Fin n) F →* GL (Fin (n + n)) F where
  toFun p := ⟨blockMatGL F p.1.val 0 (p.2.val - p.1.val) p.2.val,
    blockMatGL F p.1.inv 0 (p.2.inv - p.1.inv) p.2.inv,
    by rw [blockMatGL_mul]; simp [sub_mul, mul_sub, blockMatGL_one],
    by rw [blockMatGL_mul]; simp [sub_mul, mul_sub, blockMatGL_one]⟩
  map_one' := Units.ext (by change blockMatGL F 1 0 (1 - 1) 1 = 1; rw [sub_self, blockMatGL_one])
  map_mul' p q := Units.ext (by
    change blockMatGL F _ 0 _ _ = blockMatGL F _ 0 _ _ * blockMatGL F _ 0 _ _
    rw [blockMatGL_mul]; simp [sub_mul, mul_sub])
local notation "ι₀[" F ", " n "]" => glDoublingEmbed F n
private abbrev lowerBlock {n : ℕ} (h : GL (Fin (n + n)) F) : Matrix (Fin n) (Fin (n + n)) F :=
  Matrix.of fun i j ↦ h.val (iR i) j

/-- Determinant law for `glDoublingEmbed`: `det (ι₀ (g₁, g₂)) = det g₁ * det g₂`. -/
theorem glDoublingEmbed_det (n : ℕ) (g₁ g₂ : GL (Fin n) F) :
    ((glDoublingEmbed F n (g₁, g₂)).det : F) = (g₁.det : F) * (g₂.det : F) := by
  change (blockMatGL F g₁.val 0 (g₂.val - g₁.val) g₂.val).det = g₁.val.det * g₂.val.det
  unfold blockMatGL; rw [det_reindex_self, det_fromBlocks_zero₁₂]

private lemma rowBlock_mul_glDoublingEmbed_mem_iff {n : ℕ} (R : Subring F) (x g : GL (Fin n) F) :
    (∀ i : Fin n, ∀ j : Fin (n + n), (x.val * lowerBlock F (ι₀[F, n] (g, 1))) i j ∈ R) ↔
      (∀ i j : Fin n, x.val i j ∈ R) ∧ (∀ i j : Fin n, (x.val * g.val) i j ∈ R) := by
  have h1 (i j : Fin n) : (x.val * lowerBlock F (ι₀[F, n] (g, 1))) i (iL j) =
      x.val i j - (x.val * g.val) i j := by
    change (∑ k, x.val i k * (ι₀[F, n] (g, 1)).val (iR k) (iL j)) = _
    simp only [glDoublingEmbed, MonoidHom.coe_mk, OneHom.coe_mk, blockMatGL, reindex_apply,
      submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₁, Units.val_one]
    change (x.val * ((1 : Matrix (Fin n) (Fin n) F) - g.val)) i j = _
    rw [mul_sub, Matrix.mul_one, Matrix.sub_apply]
  have h2 (i j : Fin n) : (x.val * lowerBlock F (ι₀[F, n] (g, 1))) i (iR j) = x.val i j := by
    change (∑ k, x.val i k * (ι₀[F, n] (g, 1)).val (iR k) (iR j)) = _
    simp only [glDoublingEmbed, MonoidHom.coe_mk, OneHom.coe_mk, blockMatGL, reindex_apply,
      submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₂, Units.val_one]
    change (x.val * (1 : Matrix (Fin n) (Fin n) F)) i j = _; rw [Matrix.mul_one]
  refine ⟨fun h ↦ ⟨fun i j ↦ h2 i j ▸ h i (iR j), fun i j ↦ by
      rw [show (x.val * g.val) i j = x.val i j - (x.val i j - (x.val * g.val) i j) by ring]
      exact R.sub_mem (h2 i j ▸ h i (iR j)) (h1 i j ▸ h i (iL j))⟩, fun ⟨hx, hxg⟩ i j ↦ by
    rcases finSumFinEquiv.surjective j with ⟨j' | j', rfl⟩
    · rw [h1]; exact R.sub_mem (hx i j') (hxg i j')
    · rw [h2]; exact hx i j'⟩

private lemma revTrans_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    (Matrix.of fun i j : Fin n ↦ A j.rev i.rev) * (Matrix.of fun i j : Fin n ↦ B j.rev i.rev) =
      Matrix.of fun i j : Fin n ↦ (B * A) j.rev i.rev := by
  ext i j; change ∑ k : Fin n, A k.rev i.rev * B j.rev k.rev = (B * A) j.rev i.rev
  rw [Matrix.mul_apply, ← Equiv.sum_comp Fin.revPerm]
  exact sum_congr rfl fun k _ ↦ by simp [Fin.revPerm, mul_comm]

/-- The contragredient order-reversal automorphism `τ(g) = w₀ (g⁻¹)ᵀ w₀` on `GL_n(F)`. -/
@[expose] def glContraRevAut (n : ℕ) : GL (Fin n) F ≃* GL (Fin n) F where
  toFun g := ⟨Matrix.of fun i j ↦ g.inv j.rev i.rev, Matrix.of fun i j ↦ g.val j.rev i.rev,
    by rw [revTrans_mul]; ext i j; simp [Matrix.one_apply, Fin.rev_inj, eq_comm],
    by rw [revTrans_mul]; ext i j; simp [Matrix.one_apply, Fin.rev_inj, eq_comm]⟩
  invFun g := ⟨Matrix.of fun i j ↦ g.inv j.rev i.rev, Matrix.of fun i j ↦ g.val j.rev i.rev,
    by rw [revTrans_mul]; ext i j; simp [Matrix.one_apply, Fin.rev_inj, eq_comm],
    by rw [revTrans_mul]; ext i j; simp [Matrix.one_apply, Fin.rev_inj, eq_comm]⟩
  left_inv g := by ext i j; simp
  right_inv g := by ext i j; simp
  map_mul' g h := by exact Units.ext (revTrans_mul F g.inv h.inv).symm
local notation "τ[" F ", " n "]" => glContraRevAut F n
private def rowUnipGL {n : ℕ} (i₀ : Fin n) (t : Fin n → F) : GL (Fin n) F :=
  let N (u : Fin n → F) : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun r s ↦ if r = i₀ ∧ i₀ < s then u s else 0
  have hm (u v : Fin n → F) : (1 + N u) * (1 + N v) = 1 + N (u + v) := by
    have h0 : N u * N v = 0 := Matrix.ext fun r s ↦ by
      rw [Matrix.mul_apply]; exact sum_eq_zero fun m _ ↦ by
        dsimp [N]; by_cases h1 : r = i₀ ∧ i₀ < m <;> by_cases h2 : m = i₀ ∧ i₀ < s <;> simp [h1, h2]
    rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, h0, add_zero,
      add_assoc, add_comm (N v)]; congr 1; ext r s; dsimp [N]; split_ifs <;> simp
  ⟨1 + N t, 1 + N (-t), by rw [hm, add_neg_cancel]; ext r s; simp [N],
    by rw [hm, neg_add_cancel]; ext r s; simp [N]⟩

private lemma rowUnipGL_mem_B {n : ℕ} (i₀ : Fin n) (t : Fin n → F) :
    rowUnipGL F i₀ t ∈ B[F, n] := mem_B.mpr fun {r s} hsr ↦ by
  change (1 : Matrix (Fin n) (Fin n) F) r s + (if r = i₀ ∧ i₀ < s then t s else 0) = 0
  rw [ite_eq_right fun ⟨hr, hs⟩ ↦ absurd (hr ▸ hs) (not_lt.mpr (le_of_lt hsr)), add_zero]
  exact Matrix.one_apply_ne (ne_of_gt hsr)

private lemma mul_rowUnipGL_apply {n : ℕ} (b : GL (Fin n) F) (i₀ : Fin n) (t : Fin n → F) (r s) :
    (b * rowUnipGL F i₀ t).val r s = b.val r s + (if i₀ < s then b.val r i₀ * t s else 0) := by
  change (b.val * (1 + Matrix.of fun m k ↦ if m = i₀ ∧ i₀ < k then t k else 0)) r s = _
  rw [mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]; congr 1
  by_cases hs : i₀ < s <;> simp [hs, sum_ite_eq']
section LocalFieldSiegel
variable [ValuativeRel F]
private lemma blockMatGL_mem_int {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i j, A i j ∈ (𝒪[F] : Subring F)) (hB : ∀ i j, B i j ∈ (𝒪[F] : Subring F))
    (hC : ∀ i j, C i j ∈ (𝒪[F] : Subring F)) (hD : ∀ i j, D i j ∈ (𝒪[F] : Subring F)) r c :
    blockMatGL F A B C D r c ∈ (𝒪[F] : Subring F) := by
  obtain ⟨sr, rfl⟩ := finSumFinEquiv.surjective r; obtain ⟨sc, rfl⟩ := finSumFinEquiv.surjective c
  cases sr <;> cases sc <;> simp only [blockMatGL, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂] <;> [exact hA _ _; exact hB _ _; exact hC _ _; exact hD _ _]

private lemma glDoublingEmbed_mem_K {n : ℕ} {k : GL (Fin n) F} (hk : k ∈ K[F, n]) :
    ι₀[F, n] (k, 1) ∈ K[F, n + n] :=
  have h1 := mem_integralMatrixSubring_iff.mp (M𝒪[F, n]).one_mem
  ⟨blockMatGL_mem_int F hk.1 (fun _ _ ↦ Subring.zero_mem _)
    (fun i j ↦ Subring.sub_mem _ (h1 i j) (hk.1 i j)) h1, blockMatGL_mem_int F hk.2
    (fun _ _ ↦ Subring.zero_mem _) (fun i j ↦ Subring.sub_mem _ (h1 i j) (hk.2 i j)) h1⟩

private lemma glContraRevAut_mem_K_iff {n : ℕ} (g : GL (Fin n) F) :
    τ[F, n] g ∈ K[F, n] ↔ g ∈ K[F, n] :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ by simpa [glContraRevAut] using h2 j.rev i.rev,
     fun i j ↦ by simpa [glContraRevAut] using h1 j.rev i.rev⟩,
   fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h2 j.rev i.rev, fun i j ↦ h1 j.rev i.rev⟩⟩

private lemma rowUnipGL_mem_K {n : ℕ} (i₀ : Fin n) {t : Fin n → F}
    (ht : ∀ s, t s ∈ (𝒪[F] : Subring F)) : rowUnipGL F i₀ t ∈ K[F, n] :=
  have hadd (u : Fin n → F) (hu : ∀ s, u s ∈ (𝒪[F] : Subring F)) r s :
      ((1 : Matrix (Fin n) (Fin n) F) + Matrix.of fun r s ↦ if r = i₀ ∧ i₀ < s then u s else 0) r s
        ∈ 𝒪[F] := Subring.add_mem _ (mem_integralMatrixSubring_iff.mp (M𝒪[F, n]).one_mem r s)
      (by dsimp; split_ifs <;> [exact hu s; exact Subring.zero_mem _])
  ⟨hadd t ht, hadd (-t) fun s ↦ Subring.neg_mem _ (ht s)⟩
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private lemma det_val_K {n : ℕ} {k : GL (Fin n) F} (hk : k ∈ K[F, n]) :
    toAdd (normalizedValuation F k.det) = 0 := by
  have hdet (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i j, M i j ∈ (𝒪[F] : Subring F)) :
      M.det ∈ (𝒪[F] : Subring F) :=
    det_apply M ▸ Subring.sum_mem _ fun _ _ ↦ zsmul_mem (Subring.prod_mem _ fun _ _ ↦ hM _ _) _
  have h1 := (mem_integer_iff_toAdd_normalizedValuation_nonneg k.det).mp (hdet _ hk.1)
  have h2 := (mem_integer_iff_toAdd_normalizedValuation_nonneg k⁻¹.det).mp (hdet _ hk.2)
  rw [map_inv, map_inv, toAdd_inv] at h2; omega

/-- The Iwasawa coweight of `g ∈ GL_n(F)` via `HeckeCosetModule.iwasawaWeight`. -/
@[expose] def glIwasawaCoweight {n : ℕ} (g : GL (Fin n) F) : Multiplicative (Fin n → ℤ) :=
  HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
    (HeckeCoset.mk ⊥ K[F, n] ⟨g, Submonoid.mem_top g⟩)

private lemma coweight_mul_K {n : ℕ} (g : GL (Fin n) F) {k : GL (Fin n) F} (hk : k ∈ K[F, n]) :
    glIwasawaCoweight F (g * k) = glIwasawaCoweight F g := by
  unfold glIwasawaCoweight; congr 1; rw [HeckeCoset.mk_bot_eq_mk_bot]
  exact (show (g * k)⁻¹ * g = k⁻¹ by group) ▸ Subgroup.inv_mem _ hk

private lemma coweight_upper {n : ℕ} {b : GL (Fin n) F} (hb : b ∈ B[F, n]) :
    glIwasawaCoweight F b = coweightHom F n ⟨b, hb⟩ :=
  HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F n)
    (integralSubgroup_le_ker_coweightHom (F := F) n) hb (Subgroup.one_mem _) (mul_one b).symm

private lemma coweight_mul_upper {n : ℕ} (b : B[F, n]) (g : GL (Fin n) F) :
    glIwasawaCoweight F (b.1 * g) = coweightHom F n b * glIwasawaCoweight F g :=
  HeckeCosetModule.iwasawaWeight_mk_left_mul (exists_iwasawa_upper F n)
    (integralSubgroup_le_ker_coweightHom (F := F) n) b g

private lemma sum_coweight {n : ℕ} (g : GL (Fin n) F) :
    (∑ i : Fin n, toAdd (glIwasawaCoweight F g) i) = toAdd (normalizedValuation F g.det) := by
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_iwasawa_upper F n g
  rw [coweight_mul_K F b hk, coweight_upper F hb, map_mul, map_mul, toAdd_mul, det_val_K F hk,
    add_zero, show b.det = ∏ i : Fin n, diag ⟨b, hb⟩ i from Units.ext (by
      change b.val.det = (Units.coeHom F) (∏ i, _)
      rw [det_of_isUpperTriangular (M := b.val) (fun _ _ hij ↦ mem_B.mp hb hij), map_prod]
      exact prod_congr rfl fun i _ ↦ (diag_apply_val ⟨b, hb⟩ i).symm), map_prod, toAdd_prod]
  simp [coweightHom_apply]

/-- The Iwasawa coweight descended to left cosets `GL_n(F) ⧸ K_F`. -/
@[expose] def glCosetCoweight {n : ℕ} (q : Q[F, n]) : Multiplicative (Fin n → ℤ) :=
  Quotient.liftOn' q (glIwasawaCoweight F) fun g₁ g₂ h ↦ by
    rw [show g₂ = g₁ * (g₁⁻¹ * g₂) by group, coweight_mul_K F g₁ (QuotientGroup.leftRel_apply.mp h)]

/-- Determinant valuation descended to left cosets `GL_n(F) ⧸ K_F`. -/
@[expose] def cosetDetVal {n : ℕ} (q : Q[F, n]) : ℤ :=
  Quotient.liftOn' q (fun g ↦ toAdd (normalizedValuation F g.det)) fun g₁ g₂ h ↦ by
    rw [show g₂ = g₁ * (g₁⁻¹ * g₂) by group, map_mul, map_mul, toAdd_mul,
      det_val_K F (QuotientGroup.leftRel_apply.mp h), add_zero]

private lemma sum_cosetCoweight {n : ℕ} (q : Q[F, n]) :
    (∑ i : Fin n, toAdd (glCosetCoweight F q) i) = cosetDetVal F q :=
  QuotientGroup.induction_on q fun g ↦ sum_coweight F g

private lemma coweight_out {n : ℕ} (q : Q[F, n]) :
    glIwasawaCoweight F q.out = glCosetCoweight F q :=
  congrArg (glCosetCoweight F) (QuotientGroup.out_eq' q)

private lemma detVal_out {n : ℕ} (q : Q[F, n]) :
    toAdd (normalizedValuation F q.out.det) = cosetDetVal F q :=
  congrArg (cosetDetVal F) (QuotientGroup.out_eq' q)

private lemma cosetDetVal_smul {n : ℕ} (g : GL (Fin n) F) (q : Q[F, n]) :
    cosetDetVal F (g • q) = toAdd (normalizedValuation F g.det) + cosetDetVal F q :=
  QuotientGroup.induction_on q fun y ↦ by
    change toAdd (normalizedValuation F (g * y).det) = _; rw [map_mul, map_mul, toAdd_mul]; rfl

/-- Integrality predicate on `GL_n(F) ⧸ K_F`: `g K_F` is integral iff `g ∈ M_n(𝒪[F])`. -/
@[expose] def IsIntegralCoset {n : ℕ} (q : Q[F, n]) : Prop :=
  Quotient.liftOn' q (fun g ↦ g.val ∈ M𝒪[F, n]) fun g₁ g₂ h ↦ by
    have hk : g₁⁻¹ * g₂ ∈ K[F, n] := QuotientGroup.leftRel_apply.mp h; exact propext ⟨fun h1 ↦ by
      rw [show g₂.val = g₁.val * (g₁⁻¹ * g₂).val by rw [← Units.val_mul]; congr 1; group]
      exact (M𝒪[F, n]).mul_mem h1 (mem_integralMatrixSubring_iff.mpr hk.1), fun h2 ↦ by
      rw [show g₁.val = g₂.val * (g₁⁻¹ * g₂)⁻¹.val by rw [← Units.val_mul]; congr 1; group]
      exact (M𝒪[F, n]).mul_mem h2 (mem_integralMatrixSubring_iff.mpr hk.2)⟩

private lemma cosetCoweight_nonneg {n : ℕ} {q : Q[F, n]}
    (hq : IsIntegralCoset F q) (i : Fin n) : 0 ≤ toAdd (glCosetCoweight F q) i :=
  QuotientGroup.induction_on q (fun g hq ↦ by
    obtain ⟨b, hb, k, hk, rfl⟩ := exists_iwasawa_upper F n g; have hb_int : b.val ∈ M𝒪[F, n] := by
      rw [show b.val = (b * k).val * k⁻¹.val by rw [← Units.val_mul]; congr 1; group]
      exact (M𝒪[F, n]).mul_mem hq (mem_integralMatrixSubring_iff.mpr hk.2)
    change 0 ≤ toAdd (glIwasawaCoweight F (b * k)) i
    rw [coweight_mul_K F b hk, coweight_upper F hb, coweightHom_apply]
    exact (mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp
      (diag_apply_val ⟨b, hb⟩ i ▸ (mem_integralMatrixSubring_iff.mp hb_int) i i)) hq

/-- Normalized spherical Siegel section $f_s^\circ \in I_{P_{n,n}}(s, \chi_1, \chi_2)$. -/
@[expose] def splitDoublingGLSphericalSection {n : ℕ} (χ₁ χ₂ : ℂˣ) (s : ℂ)
    (h : GL (Fin (n + n)) F) : ℂ :=
  let w := toAdd (glIwasawaCoweight F h)
  let vA := ∑ i : Fin n, w (finSumFinEquiv (Sum.inl i))
  let vD := ∑ i : Fin n, w (finSumFinEquiv (Sum.inr i))
  (χ₁ : ℂ) ^ vA * ((χ₂ : ℂ) ^ vD)⁻¹ * (qF[F] : ℂ) ^ (-((vA - vD : ℤ) : ℂ) * (s + (n : ℂ) / 2))

/-- Normalization `f_s^∘(1) = 1` of the spherical Siegel section. -/
@[scoped simp] theorem splitDoublingGLSphericalSection_one {n : ℕ} (χ₁ χ₂ : ℂˣ) (s : ℂ) :
    splitDoublingGLSphericalSection F χ₁ χ₂ s (1 : GL (Fin (n + n)) F) = 1 := by
  have h1 : glIwasawaCoweight F (1 : GL (Fin (n + n)) F) = 1 := by
    rw [coweight_upper F (Subgroup.one_mem _)]; exact map_one _
  simp [splitDoublingGLSphericalSection, h1]

/-- Left-$B_{2n}(F)$ equivariance and right-$K_{2n}$ invariance of the spherical Siegel section. -/
theorem splitDoublingGLSphericalSection_mul_left_right {n : ℕ} (χ₁ χ₂ : ℂˣ) (s : ℂ)
    {b : GL (Fin (n + n)) F} (hb : b ∈ B[F, n + n])
    (h : GL (Fin (n + n)) F) {k : GL (Fin (n + n)) F} (hk : k ∈ K[F, n + n]) :
    splitDoublingGLSphericalSection F χ₁ χ₂ s (b * h * k) =
      splitDoublingGLSphericalSection F χ₁ χ₂ s b *
        splitDoublingGLSphericalSection F χ₁ χ₂ s h := by
  have hqne : (qF[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hqe (a b c d : ℤ) : (qF[F] : ℂ) ^ (-((a + b - (c + d) : ℤ) : ℂ) * (s + (n : ℂ) / 2)) =
      (qF[F] : ℂ) ^ (-((a - c : ℤ) : ℂ) * (s + (n : ℂ) / 2)) *
        (qF[F] : ℂ) ^ (-((b - d : ℤ) : ℂ) * (s + (n : ℂ) / 2)) := by
    rw [← Complex.cpow_add _ _ hqne]; congr 1; push_cast; ring
  unfold splitDoublingGLSphericalSection
  rw [coweight_mul_K F (b * h) hk, coweight_mul_upper F ⟨b, hb⟩ h, coweight_upper F hb]
  simp only [toAdd_mul, Pi.add_apply, sum_add_distrib, zpow_add₀ χ₁.ne_zero, zpow_add₀ χ₂.ne_zero,
    mul_inv, hqe]; ring

/-- Uniqueness of spherical Siegel sections from Borel equivariance and $K_{2n}$-invariance. -/
theorem eq_mul_splitDoublingGLSphericalSection {n : ℕ} (χ₁ χ₂ : ℂˣ) (s : ℂ)
    (Φ : GL (Fin (n + n)) F → ℂ) (hleft : ∀ (b : B[F, n + n]) (h : GL (Fin (n + n)) F),
      Φ (b.1 * h) = splitDoublingGLSphericalSection F χ₁ χ₂ s b.1 * Φ h)
    (hright : ∀ (h : GL (Fin (n + n)) F) (k : K[F, n + n]), Φ (h * k.1) = Φ h)
    (h : GL (Fin (n + n)) F) : Φ h = Φ 1 * splitDoublingGLSphericalSection F χ₁ χ₂ s h := by
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_iwasawa_upper F (n + n) h
  have h1 := splitDoublingGLSphericalSection_mul_left_right F χ₁ χ₂ s hb 1 hk
  rw [mul_one, splitDoublingGLSphericalSection_one, mul_one] at h1
  rw [hright b ⟨k, hk⟩, h1, show Φ b = splitDoublingGLSphericalSection F χ₁ χ₂ s b * Φ 1 by
    simpa only [mul_one] using hleft ⟨b, hb⟩ 1, mul_comm]
end LocalFieldSiegel
end SplitDoublingGeometry
local notation "ι₀[" F ", " n "]" => glDoublingEmbed F n
local notation "τ[" F ", " n "]" => glContraRevAut F n
section HermiteAndGodement
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private abbrev detWt {n : ℕ} (χ s : ℂ) (q : Q[F, n]) : ℂ :=
  χ ^ cosetDetVal F q * (qF[F] : ℂ) ^ (-(cosetDetVal F q : ℂ) * (s + (n : ℂ) / 2))

private def finGtEquiv {n : ℕ} (i : Fin n) : { j : Fin n // i < j } ≃ Fin (n - 1 - (i : ℕ)) :=
  ⟨fun ⟨j, hj⟩ ↦ ⟨(j : ℕ) - (i : ℕ) - 1, by have := Fin.lt_def.mp hj; omega⟩,
   fun k ↦ ⟨⟨(i : ℕ) + 1 + (k : ℕ), by omega⟩, Fin.lt_def.mpr (by dsimp; omega)⟩,
   fun ⟨_, hj⟩ ↦ by ext; dsimp; have := Fin.lt_def.mp hj; omega, fun _ ↦ by ext; dsimp; omega⟩

private lemma coweight_rev {n : ℕ} (g : GL (Fin n) F) (i : Fin n) :
    toAdd (glIwasawaCoweight F (τ[F, n] g)) i = -toAdd (glIwasawaCoweight F g) i.rev := by
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_iwasawa_upper F n g; have hbi := Subgroup.inv_mem _ hb
  have hτb : τ[F, n] b ∈ B[F, n] := mem_B.mpr fun {_ _} h ↦ mem_B.mp hbi (Fin.rev_lt_rev.mpr h)
  rw [map_mul, coweight_mul_K F _ ((glContraRevAut_mem_K_iff F k).mpr hk), coweight_mul_K F b hk,
    coweight_upper F hτb, coweight_upper F hb, coweightHom_apply, coweightHom_apply]
  have hd : diag ⟨τ[F, n] b, hτb⟩ i = (diag ⟨b, hb⟩ i.rev)⁻¹ := Units.ext (by
    have h1 : (diag ⟨b⁻¹, hbi⟩ i.rev : F) = b.inv i.rev i.rev := diag_apply_val ⟨b⁻¹, hbi⟩ i.rev
    rw [diag_apply_val]; change b.inv i.rev i.rev = _
    rw [← h1]; exact congrArg Units.val (congrFun (map_inv (diag (R := F)) ⟨b, hb⟩) i.rev))
  rw [hd, map_inv, toAdd_inv]

/-- The descended involution `g K_F ↦ τ(g) K_F` on `GL_n(F) ⧸ K_F`. -/
@[expose] def glContraRevCosetEquiv (n : ℕ) : (Q[F, n]) ≃ (Q[F, n]) :=
  let fwd : (Q[F, n]) → (Q[F, n]) := fun q ↦
    Quotient.liftOn' q (fun g ↦ QuotientGroup.mk (τ[F, n] g)) fun _ _ h ↦ Quotient.sound' (by
      rw [QuotientGroup.leftRel_apply] at h ⊢; rw [← map_inv, ← map_mul]
      exact (glContraRevAut_mem_K_iff F _).mpr h)
  ⟨fwd, fwd, fun q ↦ QuotientGroup.induction_on q fun g ↦ congrArg _ ((τ[F, n]).left_inv g),
    fun q ↦ QuotientGroup.induction_on q fun g ↦ congrArg _ ((τ[F, n]).left_inv g)⟩
local notation "τQ[" F ", " n "]" => glContraRevCosetEquiv F n
private lemma cosetDetVal_rev {n : ℕ} (q : Q[F, n]) :
    cosetDetVal F (τQ[F, n] q) = -cosetDetVal F q :=
  QuotientGroup.induction_on q fun y ↦ by
    rw [← sum_cosetCoweight, ← sum_cosetCoweight]
    change (∑ i, toAdd (glIwasawaCoweight F (τ[F, n] y)) i) = _
    simp_rw [coweight_rev, sum_neg_distrib]; exact congrArg Neg.neg (Equiv.sum_comp Fin.revPerm _)

/-- Exact Hermite normal form cardinality of integral left cosets `y K_F ⊂ M_n(𝒪[F])` with fixed
non-negative Iwasawa coweight `a : Fin n → ℕ`: `#T(a) = ∏ i : Fin n, q^{(n - 1 - i) a_i}`. -/
theorem natCard_integralCosetFiber {n : ℕ} (a : Fin n → ℕ) :
    let S := { q : Q[F, n] //
      IsIntegralCoset F q ∧ glCosetCoweight F q = ofAdd (fun i ↦ (a i : ℤ)) }
    Finite S ∧ Nat.card S = ∏ i : Fin n, (qF[F]) ^ ((n - 1 - (i : ℕ)) * a i) := by
  intro S; obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F; have hϖ_eq := (isUniformizer_def ϖ).mp hϖ
  obtain ⟨ϖ_int, hϖ_irr, hϖ_coe⟩ := (isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  let I (k : ℕ) : Ideal 𝒪[F] := Ideal.span ({ϖ_int ^ k} : Set 𝒪[F])
  have hcard_I (k : ℕ) : Nat.card (𝒪[F] ⧸ I k) = (qF[F]) ^ k := by
    rw [show I k = (Ideal.span {ϖ_int}) ^ k from (Ideal.span_singleton_pow _ _).symm,
      ← hϖ_irr.maximalIdeal_eq]; exact IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow k
  have hfin_I (k : ℕ) : Finite (𝒪[F] ⧸ I k) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_I]; exact pow_ne_zero _ Finite.card_pos.ne')
  let P := { p : Fin n × Fin n // p.1 < p.2 }; let Params := ∀ p : P, 𝒪[F] ⧸ I (a p.1.1)
  let hnfM (c : Params) : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if hij : i < j then ((c ⟨(i, j), hij⟩).out : F) else if i = j then (ϖ : F) ^ a i else 0
  have hnfM_up (c : Params) : (hnfM c).IsUpperTriangular := fun i j hji ↦ by
    have hlt : j < i := hji; simp [hnfM, not_lt.mpr (le_of_lt hlt), ne_of_gt hlt]
  let hnfGL (c : Params) : GL (Fin n) F := nonsingInvUnit (hnfM c) (by
    rw [det_of_isUpperTriangular (hnfM_up c)]
    exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ ↦ by simp [hnfM, ϖ.ne_zero]))
  have hnfGL_mem (c : Params) : IsIntegralCoset F (QuotientGroup.mk (hnfGL c)) ∧
      glCosetCoweight F (QuotientGroup.mk (hnfGL c)) = ofAdd (fun i ↦ (a i : ℤ)) := by
    have hB : hnfGL c ∈ B[F, n] := mem_B.mpr fun {_ _} hji ↦ hnfM_up c hji
    refine ⟨mem_integralMatrixSubring_iff.mpr fun i j ↦ by
      change hnfM c i j ∈ (𝒪[F] : Subring F); dsimp only [hnfM, of_apply]
      split_ifs <;> [exact (c _).out.2; (rw [← hϖ_coe, ← Subring.coe_pow]; exact (ϖ_int ^ a i).2);
        exact Subring.zero_mem _], ?_⟩
    change glIwasawaCoweight F (hnfGL c) = _; rw [coweight_upper F hB]; ext1; ext i
    have hd : diag ⟨hnfGL c, hB⟩ i = ϖ ^ a i :=
      Units.ext (by rw [diag_apply_val]; change hnfM c i i = _; simp [hnfM])
    simp [coweightHom_apply, hd, map_pow, hϖ_eq]
  let toS : Params → S := fun c ↦ ⟨QuotientGroup.mk (hnfGL c), hnfGL_mem c⟩
  have hinj : Function.Injective toS := fun c₁ c₂ heq ↦ by
    let k := (hnfGL c₁)⁻¹ * hnfGL c₂
    have hrel : k ∈ K[F, n] := QuotientGroup.leftRel_apply.mp (Quotient.exact' (congrArg (·.1) heq))
    have hkB : k ∈ B[F, n] := Subgroup.mul_mem _ (Subgroup.inv_mem _ (mem_B.mpr fun {_ _} h ↦
      hnfM_up c₁ h)) (mem_B.mpr fun {_ _} h ↦ hnfM_up c₂ h)
    have hmul : hnfM c₁ * k.val = hnfM c₂ := congrArg Units.val (mul_inv_cancel_left (hnfGL c₁) _)
    have hk_diag (i : Fin n) : k.val i i = 1 := by
      have hi := congrFun (congrFun hmul i) i; rw [Matrix.mul_apply, sum_eq_single i] at hi
      · simp only [hnfM, of_apply, lt_irrefl, ↓reduceDIte, ↓reduceIte] at hi
        exact mul_left_cancel₀ (pow_ne_zero (a i) ϖ.ne_zero) (by simpa using hi)
      · exact fun r _ hri ↦ by rcases lt_or_gt_of_ne hri with h | h <;>
          [rw [hnfM_up c₁ h, zero_mul]; rw [mem_B.mp hkB h, mul_zero]]
      · exact fun h ↦ absurd (mem_univ i) h
    have hstep : ∀ d : ℕ, ∀ (i j : Fin n) (hij : i < j), (j : ℕ) - (i : ℕ) ≤ d →
        c₁ ⟨(i, j), hij⟩ = c₂ ⟨(i, j), hij⟩ ∧ k.val i j = 0 := by
      intro d; induction d with
      | zero => exact fun _ _ hij hle ↦ absurd hle (by have := Fin.lt_def.mp hij; omega)
      | succ d ih =>
        intro i j hij hle; have hentry := congrFun (congrFun hmul i) j
        rw [Matrix.mul_apply, ← sum_subset (subset_univ ({i, j} : Finset (Fin n))) (fun r _ hr ↦ by
            rcases lt_or_gt_of_ne (show r ≠ i from fun h ↦ hr (by simp [h])) with hlt | hgt
            · rw [hnfM_up c₁ hlt, zero_mul]
            · rcases lt_or_gt_of_ne (show r ≠ j from fun h ↦ hr (by simp [h])) with hrlt | hrgt
              · rw [(ih r j hrlt (by have := Fin.lt_def.mp hgt; omega)).2, mul_zero]
              · rw [mem_B.mp hkB hrgt, mul_zero]),
          sum_pair (ne_of_lt hij), hk_diag j, mul_one] at hentry
        simp only [hnfM, of_apply, lt_irrefl, hij, ↓reduceDIte, ↓reduceIte] at hentry
        have hceq : c₁ ⟨(i, j), hij⟩ = c₂ ⟨(i, j), hij⟩ := by
          rw [← Quotient.out_eq (c₁ _), ← Quotient.out_eq (c₂ _)]
          exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨⟨k.val i j, hrel.1 i j⟩,
            Subtype.ext (by
              change ((c₂ _).out : F) - ((c₁ _).out : F) = ((ϖ_int ^ a i : 𝒪[F]) : F) * k.val i j
              rw [Subring.coe_pow, hϖ_coe]; linear_combination -hentry)⟩)).symm
        exact ⟨hceq, mul_left_cancel₀ (pow_ne_zero (a i) ϖ.ne_zero)
          (by rw [hceq] at hentry; linear_combination hentry)⟩
    funext ⟨⟨i, j⟩, hij⟩; exact (hstep n i j hij (by omega)).1
  have hsurj : Function.Surjective toS := by
    rintro ⟨q, hy_int, hy_cw⟩; induction q using QuotientGroup.induction_on with | H y =>
    obtain ⟨b₀, hb₀, k₀, hk₀, rfl⟩ := exists_iwasawa_upper F n y
    have hb₀_int : b₀.val ∈ M𝒪[F, n] := by
      rw [show b₀.val = (b₀ * k₀).val * k₀⁻¹.val by rw [← Units.val_mul]; congr 1; group]
      exact (M𝒪[F, n]).mul_mem hy_int (mem_integralMatrixSubring_iff.mpr hk₀.2)
    change glIwasawaCoweight F (b₀ * k₀) = _ at hy_cw; rw [coweight_mul_K F b₀ hk₀,
      coweight_upper F hb₀] at hy_cw
    let d : Fin n → Fˣ := fun i ↦ (diag ⟨b₀, hb₀⟩ i)⁻¹ * ϖ ^ a i
    have hd_v (i : Fin n) : toAdd (normalizedValuation F (d i)) = 0 := by
      have hi := congrFun (congrArg toAdd hy_cw) i; rw [coweightHom_apply] at hi
      simp [d, map_mul, map_inv, map_pow, hϖ_eq, hi]
    let kd := diagGL d; let b₁ := b₀ * kd; have hkd_K : kd ∈ K[F, n] := by
      have hi : kd⁻¹ = diagGL (fun i ↦ (d i)⁻¹) := (map_inv (diagGL (k := F) (ι := Fin n)) d).symm
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> [simp only [kd, diagGL_coe, diagonal_apply];
        rw [hi, diagGL_coe, diagonal_apply]] <;> split_ifs <;> first | exact Subring.zero_mem _ |
        exact (mem_integer_iff_toAdd_normalizedValuation_nonneg _).mpr
          (by simp [hd_v, map_inv, toAdd_inv])
    have hstep : ∀ k : ℕ, ∃ b : GL (Fin n) F, b ∈ B[F, n] ∧ b.val ∈ M𝒪[F, n] ∧
        QuotientGroup.mk (s := K[F, n]) b = QuotientGroup.mk (b₀ * k₀) ∧
        (∀ i, b.val i i = (ϖ : F) ^ a i) ∧ (∀ (i j : Fin n), i < j → n - k ≤ (i : ℕ) →
          ∃ r : 𝒪[F] ⧸ I (a i), b.val i j = (r.out : F)) := by
      intro k; induction k with
      | zero => exact ⟨b₁, Subgroup.mul_mem _ hb₀ (mem_B.mpr fun {_ _} h ↦ by
            rw [show kd.val = diagonal (fun i ↦ (d i : F)) from diagGL_coe d]
            exact diagonal_apply_ne _ (ne_of_gt h)),
          (M𝒪[F, n]).mul_mem hb₀_int (mem_integralMatrixSubring_iff.mpr hkd_K.1),
          Quotient.sound' (by
            rw [QuotientGroup.leftRel_apply, show b₁⁻¹ * (b₀ * k₀) = kd⁻¹ * k₀ by dsimp [b₁]; group]
            exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hkd_K) hk₀), fun i ↦ by
            rw [show b₁.val = b₀.val * diagonal (fun j ↦ (d j : F)) from diagGL_coe d ▸ rfl,
              Matrix.mul_diagonal, ← diag_apply_val ⟨b₀, hb₀⟩ i]
            change ((diag ⟨b₀, hb₀⟩ i * d i : Fˣ) : F) = _; simp [d], fun _ _ _ h ↦ by omega⟩
      | succ k ih =>
        obtain ⟨b, hbB, hbI, hbq, hbd, hbred⟩ := ih; by_cases hklt : k < n
        · let i₀ : Fin n := ⟨n - 1 - k, by omega⟩; have hbI' := mem_integralMatrixSubring_iff.mp hbI
          have hquot (s : Fin n) : ∃ t : 𝒪[F], (Ideal.Quotient.mk (I (a i₀))
              ⟨b.val i₀ s, hbI' i₀ s⟩).out - ⟨b.val i₀ s, hbI' i₀ s⟩ = ϖ_int ^ a i₀ * t :=
            Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.out_eq _))
          let t : Fin n → F := fun s ↦ ((hquot s).choose : F); let V := rowUnipGL F i₀ t
          have hV_K : V ∈ K[F, n] := rowUnipGL_mem_K F i₀ fun s ↦ (hquot s).choose.2
          refine ⟨b * V, Subgroup.mul_mem _ hbB (rowUnipGL_mem_B F i₀ t), (M𝒪[F, n]).mul_mem hbI
            (mem_integralMatrixSubring_iff.mpr hV_K.1), (Quotient.sound' (by
              rw [QuotientGroup.leftRel_apply, show (b * V)⁻¹ * b = V⁻¹ by group]
              exact Subgroup.inv_mem _ hV_K)).trans hbq, fun i ↦ by
              rw [mul_rowUnipGL_apply]; by_cases hlt : i₀ < i <;>
                simp [hlt, hbd i, (fun h ↦ mem_B.mp hbB h)], fun i j hij hge ↦ ?_⟩
          rw [mul_rowUnipGL_apply]; by_cases heq : i = i₀
          · subst heq; refine ⟨Ideal.Quotient.mk (I (a i₀)) ⟨b.val i₀ j, hbI' i₀ j⟩, ?_⟩
            simp only [hij, ↓reduceIte]; rw [hbd i₀]
            have hq := congrArg (fun x : 𝒪[F] ↦ (x : F)) (hquot j).choose_spec
            change ((Ideal.Quotient.mk (I (a i₀)) _).out : F) - b.val i₀ j =
              ((ϖ_int ^ a i₀ : 𝒪[F]) : F) * t j at hq
            rw [Subring.coe_pow, hϖ_coe] at hq; linear_combination -hq
          · have hgt : i₀ < i := Fin.lt_def.mpr (by
              have hne : (i : ℕ) ≠ n - 1 - k := fun h ↦ heq (Fin.ext h); dsimp [i₀]; omega)
            rw [mem_B.mp hbB hgt, zero_mul, ite_self, add_zero]
            exact hbred i j hij (by have := Fin.lt_def.mp hgt; dsimp [i₀] at this; omega)
        · exact ⟨b, hbB, hbI, hbq, hbd, fun i j hij _ ↦ hbred i j hij (by omega)⟩
    obtain ⟨b, hbB, _, hbq, hbd, hbred⟩ := hstep n
    have hb' (i j : Fin n) (hij : i < j) := hbred i j hij (by omega)
    refine ⟨fun p ↦ (hb' p.1.1 p.1.2 p.2).choose, Subtype.ext ?_⟩
    dsimp only [toS]; rw [← hbq]; congr 1; apply Units.ext; ext i j
    change hnfM (fun p ↦ (hb' p.1.1 p.1.2 p.2).choose) i j = b.val i j
    dsimp only [hnfM, of_apply]; split_ifs with h1 h2
    · exact (hb' i j h1).choose_spec.symm
    · exact h2 ▸ (hbd i).symm
    · exact (mem_B.mp hbB (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))).symm
  let e : Params ≃ S := Equiv.ofBijective toS ⟨hinj, hsurj⟩
  have : Finite Params := @Pi.finite P (fun p ↦ 𝒪[F] ⧸ I (a p.1.1)) _ fun p ↦ hfin_I (a p.1.1)
  refine ⟨Finite.of_equiv Params e, ?_⟩; rw [Nat.card_congr e.symm, Nat.card_pi]; simp_rw [hcard_I]
  let eP : P ≃ Σ i : Fin n, { j : Fin n // i < j } :=
    ⟨fun ⟨⟨i, j⟩, h⟩ ↦ ⟨i, ⟨j, h⟩⟩, fun ⟨i, ⟨j, h⟩⟩ ↦ ⟨(i, j), h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.prod_equiv eP (fun x : P ↦ (qF[F]) ^ a x.1.1)
      (fun x : Σ i : Fin n, { j : Fin n // i < j } ↦ (qF[F]) ^ a x.1) (fun _ ↦ rfl),
    Fintype.prod_sigma]
  exact prod_congr rfl fun i _ ↦ by
    dsimp only; rw [prod_const, card_univ, ← pow_mul, mul_comm (a i),
      Fintype.card_congr (finGtEquiv i), Fintype.card_fin]

private lemma hasSum_const_of_finite {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    (hfin : Finite α) (c : β) : HasSum (fun _ : α ↦ c) (Nat.card α • c) := by
  cases @nonempty_fintype α hfin with | intro _ =>
  simpa only [sum_const, card_univ, ← Nat.card_eq_fintype_card] using hasSum_fintype fun _ : α ↦ c

/-- Positive square root `√q ∈ ℂˣ` of the residue cardinality `q = #𝓀[F]`. -/
@[expose] def sqrtResidueCard : ℂˣ := Units.mk0 ((Real.sqrt (qF[F]) : ℝ) : ℂ)
  (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Finite.card_pos)))

private lemma sqrtCard_zpow (m : ℤ) :
    ((sqrtResidueCard F : ℂ) ^ m) = (qF[F] : ℂ) ^ ((m : ℂ) / 2) := by
  have hq : (0 : ℝ) ≤ (qF[F] : ℝ) := Nat.cast_nonneg _
  rw [sqrtResidueCard, Units.val_mk0, ← Complex.ofReal_zpow,
    show (qF[F] : ℂ) = ((qF[F] : ℝ) : ℂ) by norm_cast,
    show ((m : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hq]
  congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hq]; congr 1; ring

private lemma borelModulus_exp_eq {n : ℕ} (a : Fin n → ℤ) :
    (∑ i : Fin n, ∑ k ∈ univ.filter (fun k : Fin n ↦ i < k), (a k - a i)) =
      ∑ i : Fin n, (2 * (i : ℤ) + 1 - (n : ℤ)) * a i := by
  have hlt (k : Fin n) : (univ.filter fun i : Fin n ↦ i < k).card = (k : ℕ) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (⟨fun ⟨i, hi⟩ ↦ ⟨i, Fin.lt_def.mp hi⟩,
      fun j ↦ ⟨⟨j, lt_trans j.isLt k.isLt⟩, Fin.lt_def.mpr j.isLt⟩, fun ⟨_, _⟩ ↦ rfl,
      fun _ ↦ rfl⟩ : { i : Fin n // i < k } ≃ Fin (k : ℕ)), Fintype.card_fin]
  have hgt (i : Fin n) : (univ.filter fun k : Fin n ↦ i < k).card = n - 1 - (i : ℕ) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (finGtEquiv i), Fintype.card_fin]
  simp_rw [sum_sub_distrib, sum_filter]; rw [sum_comm (s := univ) (t := univ), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hlt, hgt]
  have hi := i.isLt; rw [show ((n - 1 - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℤ) by
    rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]; simp]; ring

/-- The Iwasawa spherical vector `φ_α(g) = (∏ i, α_i^{λ_i(g)}) · δ_B^{1/2}(λ(g))`. -/
@[expose] def glIwasawaSphericalVec {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) F) : ℂ :=
  (∏ i : Fin n, (α i : ℂ) ^ toAdd (glIwasawaCoweight F g) i) *
    (glBorelModulusSqrt n (sqrtResidueCard F) (glIwasawaCoweight F g) : ℂ)
local notation "φ[" F ", " α "]" => glIwasawaSphericalVec F α
private lemma sphVec_one {n : ℕ} (α : Fin n → ℂˣ) : φ[F, α] (1 : GL (Fin n) F) = 1 := by
  rw [glIwasawaSphericalVec, show glIwasawaCoweight F (1 : GL (Fin n) F) = 1 by
    rw [coweight_upper F (Subgroup.one_mem _)]; exact map_one _]; simp

private lemma sphVec_mul_K {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) F) {k : GL (Fin n) F}
    (hk : k ∈ K[F, n]) : φ[F, α] (g * k) = φ[F, α] g := by
  simp only [glIwasawaSphericalVec, coweight_mul_K F g hk]

private lemma sphVec_mul_upper {n : ℕ} (α : Fin n → ℂˣ) (b : B[F, n]) (g : GL (Fin n) F) :
    φ[F, α] (b.1 * g) = φ[F, α] b.1 * φ[F, α] g := by
  unfold glIwasawaSphericalVec; rw [coweight_mul_upper F b g, coweight_upper F b.2,
    (glBorelModulusSqrt n (sqrtResidueCard F)).map_mul, Units.val_mul]
  simp only [toAdd_mul, Pi.add_apply, zpow_add₀ (α _).ne_zero, prod_mul_distrib]; ring

private lemma sphVec_rev {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) F) :
    φ[F, α] (τ[F, n] g) = φ[F, fun i ↦ (α i.rev)⁻¹] g := by
  unfold glIwasawaSphericalVec; congr 1
  · rw [← Equiv.prod_comp Fin.revPerm]
    exact prod_congr rfl fun i _ ↦ by simp [Fin.revPerm, coweight_rev]
  · simp only [glBorelModulusSqrt_apply, Units.val_zpow_eq_zpow_val]; congr 1
    rw [borelModulus_exp_eq, borelModulus_exp_eq, ← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.revPerm_apply, coweight_rev, Fin.rev_rev, Fin.val_rev]; have hi := i.isLt
    rw [show ((n - ((i : ℕ) + 1) : ℕ) : ℤ) = (n : ℤ) - ((i : ℕ) : ℤ) - 1 by
      rw [Int.ofNat_sub (by omega)]; push_cast; ring]; ring

private def absSatake {n : ℕ} (α : Fin n → ℂˣ) : Fin n → ℂˣ := fun i ↦
  Units.mk0 (‖(α i : ℂ)‖ : ℂ) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (α i).ne_zero))

private lemma sphVec_abs {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) F) :
    φ[F, absSatake α] g = (‖φ[F, α] g‖ : ℂ) := by
  unfold glIwasawaSphericalVec; rw [norm_mul, norm_prod, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  · exact prod_congr rfl fun i _ ↦ by simp [absSatake, Complex.ofReal_zpow, norm_zpow]
  · simp only [glBorelModulusSqrt_apply, Units.val_zpow_eq_zpow_val, sqrtResidueCard, Units.val_mk0,
      ← Complex.ofReal_zpow, Complex.norm_real,
      Real.norm_of_nonneg (zpow_nonneg (Real.sqrt_nonneg _) _)]

private lemma hasSum_sphVec {n : ℕ} [DecidablePred (IsIntegralCoset F (n := n))]
    (α : Fin n → ℂˣ) (χ s : ℂ)
    (hconv : ∀ i : Fin n, ‖(α i : ℂ) * χ‖ * (qF[F] : ℝ) ^ (-(s.re + 1 / 2)) < 1) :
    let f : (Q[F, n]) → ℂ := fun q ↦
      if IsIntegralCoset F q then φ[F, α] q.out * detWt F χ s q else 0
    Summable (fun q ↦ ‖f q‖) ∧ HasSum f
      (splitDoublingGLStandardLFactor (qF[F]) (fun i ↦ (α i : ℂ)) χ (s + 1 / 2)) := by
  have hqne : (qF[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  let c : Fin n → ℂ := fun i ↦ (α i : ℂ) * χ * (qF[F] : ℂ) ^ (-(s + 1 / 2))
  obtain ⟨hnorm_c, hsum_c⟩ := hasSum_fin_nat_prod_pow c fun i ↦ by
    dsimp only [c]; rw [norm_mul, norm_qpow_neg (Finite.card_pos (α := 𝓀[F]))]
    simpa [Complex.add_re] using hconv i
  let val (a : Fin n → ℕ) : ℂ := (∏ i, (α i : ℂ) ^ a i) *
    (glBorelModulusSqrt n (sqrtResidueCard F) (ofAdd (fun i ↦ (a i : ℤ))) : ℂ) *
    (χ ^ (∑ i, a i) * (qF[F] : ℂ) ^ (-((∑ i, a i : ℕ) : ℂ) * (s + (n : ℂ) / 2)))
  have hprod (a : Fin n → ℕ) :
      (∏ i : Fin n, (qF[F] : ℂ) ^ ((n - 1 - (i : ℕ)) * a i)) * val a = ∏ i, c i ^ a i := by
    dsimp only [val, c]; rw [glBorelModulusSqrt_apply, Units.val_zpow_eq_zpow_val, toAdd_ofAdd,
      borelModulus_exp_eq, sqrtCard_zpow, ← prod_pow_eq_pow_sum]
    have hq_eq : (∏ i : Fin n, (qF[F] : ℂ) ^ ((n - 1 - (i : ℕ)) * a i)) *
        (qF[F] : ℂ) ^ (((∑ i : Fin n, (2 * (i : ℤ) + 1 - (n : ℤ)) * (a i : ℤ) : ℤ) : ℂ) / 2) *
        (qF[F] : ℂ) ^ (-((∑ i : Fin n, a i : ℕ) : ℂ) * (s + (n : ℂ) / 2)) =
        ∏ i : Fin n, ((qF[F] : ℂ) ^ (-(s + 1 / 2))) ^ a i := by
      rw [mul_assoc, ← Complex.cpow_add _ _ hqne, Nat.cast_sum, Int.cast_sum, sum_div,
        ← sum_neg_distrib, sum_mul, ← sum_add_distrib, ← prod_cpow univ hqne, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hqne, ← cpow_mul_nat hqne]
      congr 1; have hi := i.isLt; push_cast
      rw [show ((n - 1 - (i : ℕ) : ℕ) : ℂ) = (n : ℂ) - 1 - (i : ℂ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp]; ring
    have hc_prod : (∏ i, (α i : ℂ) ^ a i) * (∏ i, χ ^ a i) *
        (∏ i, ((qF[F] : ℂ) ^ (-(s + 1 / 2))) ^ a i) = ∏ i, c i ^ a i := by
      simp_rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ by dsimp [c]; ring
    linear_combination ((∏ i, (α i : ℂ) ^ a i) * (∏ i, χ ^ a i)) * hq_eq + hc_prod
  let S_int := { q : Q[F, n] // IsIntegralCoset F q }
  let Fv (q : S_int) : ℂ := φ[F, α] q.1.out * detWt F χ s q.1
  let φ_c : S_int → (Fin n → ℕ) := fun q i ↦ (toAdd (glCosetCoweight F q.1) i).toNat
  let eFib (a : Fin n → ℕ) : { q : S_int // φ_c q = a } ≃ { q : Q[F, n] //
      IsIntegralCoset F q ∧ glCosetCoweight F q = ofAdd (fun i ↦ (a i : ℤ)) } :=
    ⟨fun ⟨⟨q, hq⟩, hφ⟩ ↦ ⟨q, hq, by ext1; ext i; rw [toAdd_ofAdd, ← congrFun hφ i,
        Int.toNat_of_nonneg (cosetCoweight_nonneg F hq i)]⟩,
     fun ⟨q, hq, hcw⟩ ↦ ⟨⟨q, hq⟩, funext fun i ↦ by
       dsimp [φ_c]; rw [hcw, toAdd_ofAdd, Int.toNat_natCast]⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hfib (a : Fin n → ℕ) :
      HasSum (fun q : { q : S_int // φ_c q = a } ↦ Fv q.1) (∏ i, c i ^ a i) ∧
      HasSum (fun q : { q : S_int // φ_c q = a } ↦ ‖Fv q.1‖) ‖∏ i, c i ^ a i‖ := by
    have hcard := natCard_integralCosetFiber F a
    have hcard' := (Nat.card_congr (eFib a)).trans hcard.2
    have hfin : Finite { q : S_int // φ_c q = a } := @Finite.of_equiv _ _ hcard.1 (eFib a).symm
    have hconst (q : { q : S_int // φ_c q = a }) : Fv q.1 = val a := by
      have hcw' : glCosetCoweight F q.1.1 = ofAdd (fun i ↦ (a i : ℤ)) := (eFib a q).2.2
      have hdet : ((∑ i : Fin n, a i : ℕ) : ℤ) = cosetDetVal F q.1.1 := by
        rw [← sum_cosetCoweight, hcw', Nat.cast_sum]; simp
      dsimp only [Fv, detWt, val, glIwasawaSphericalVec]
      simp only [coweight_out, hcw', ← hdet, toAdd_ofAdd, zpow_natCast, Int.cast_natCast]
    have hnorm_eq : (Nat.card { q : S_int // φ_c q = a } : ℝ) * ‖val a‖ = ‖∏ i, c i ^ a i‖ := by
      rw [← hprod a]
      conv_rhs => rw [norm_mul, norm_prod]
      rw [hcard', Nat.cast_prod]; congr 1
      exact prod_congr rfl fun i _ ↦ by rw [norm_pow, Complex.norm_natCast]; push_cast; rfl
    exact ⟨by simpa [nsmul_eq_mul, hcard', hprod a] using
        (hasSum_const_of_finite hfin (val a)).congr_fun hconst,
      by have hs := (hasSum_const_of_finite hfin ‖val a‖).congr_fun fun q ↦ congrArg norm (hconst q)
         rwa [nsmul_eq_mul, hnorm_eq] at hs⟩
  have hsig_n : Summable (fun x : Σ a : Fin n → ℕ, { q : S_int // φ_c q = a } ↦ ‖Fv x.2.1‖) :=
    (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun a ↦ (hfib a).2.summable, by simp_rw [fun a ↦ (hfib a).2.tsum_eq]; exact hnorm_c⟩
  have hsig_s : HasSum (fun x : Σ a : Fin n → ℕ, { q : S_int // φ_c q = a } ↦ Fv x.2.1)
      (∏ i, (1 - c i)⁻¹) := by
    have hs := Summable.of_norm hsig_n
    rw [hs.hasSum_iff, hs.tsum_sigma' fun a ↦ (hfib a).1.summable]
    simp_rw [fun a ↦ (hfib a).1.tsum_eq]; exact hsum_c.tsum_eq
  exact summable_hasSum_of_ite (((Equiv.sigmaFiberEquiv φ_c).summable_iff (f := fun q ↦ ‖Fv q‖)).mp
    hsig_n) (((Equiv.sigmaFiberEquiv φ_c).hasSum_iff (f := Fv)).mp hsig_s)

/-- Integrality `(0, z⁻¹) h ∈ M_{n × 2n}(𝒪[F])` descended to `z K_F ∈ GL_n(F) ⧸ K_F`. -/
@[expose] def godementRowInt {n : ℕ} (q : Q[F, n]) (h : GL (Fin (n + n)) F) : Prop :=
  Quotient.liftOn' q (fun z ↦ ∀ i j,
      (z.inv * Matrix.of fun r c ↦ h.val (finSumFinEquiv (Sum.inr r)) c) i j ∈ (𝒪[F] : Subring F))
    fun z₁ z₂ hz ↦ by
      have hk : z₁⁻¹ * z₂ ∈ K[F, n] := QuotientGroup.leftRel_apply.mp hz
      have htr (A B u : GL (Fin n) F) (hu : ∀ i j, u.val i j ∈ (𝒪[F] : Subring F))
          (hEq : B.inv = u.val * A.inv) (hA : ∀ i j, (A.inv * lowerBlock F h) i j ∈ 𝒪[F]) i j :
          (B.inv * lowerBlock F h) i j ∈ 𝒪[F] := by
        rw [hEq, Matrix.mul_assoc, Matrix.mul_apply]
        exact Subring.sum_mem _ fun r _ ↦ Subring.mul_mem _ (hu i r) (hA r j)
      exact propext ⟨htr z₁ z₂ (z₁⁻¹ * z₂)⁻¹ hk.2 (congrArg Units.val (by group :
          z₂⁻¹ = (z₁⁻¹ * z₂)⁻¹ * z₁⁻¹)), htr z₂ z₁ (z₁⁻¹ * z₂) hk.1 (congrArg Units.val (by group :
          z₁⁻¹ = (z₁⁻¹ * z₂) * z₂⁻¹))⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma rowInt_mul_K {n : ℕ} (q : Q[F, n]) (h : GL (Fin (n + n)) F)
    {u : GL (Fin (n + n)) F} (hu : u ∈ K[F, n + n]) :
    godementRowInt F q (h * u) ↔ godementRowInt F q h :=
  QuotientGroup.induction_on q fun z ↦ by
    have hst (A B v : GL (Fin (n + n)) F) (hv : ∀ i j, v.val i j ∈ (𝒪[F] : Subring F))
        (hEq : B = A * v) (hA : ∀ i j, (z.inv * lowerBlock F A) i j ∈ 𝒪[F]) i j :
        (z.inv * lowerBlock F B) i j ∈ 𝒪[F] := by
      rw [hEq, show lowerBlock F (A * v) = lowerBlock F A * v.val from Matrix.ext fun _ _ ↦ rfl,
        ← Matrix.mul_assoc, Matrix.mul_apply]
      exact Subring.sum_mem _ fun m _ ↦ Subring.mul_mem _ (hA i m) (hv m j)
    exact ⟨hst (h * u) h u⁻¹ hu.2 (by group), hst h (h * u) u hu.1 rfl⟩

private lemma rowInt_doubling_iff {n : ℕ} (q_w q_y : Q[F, n]) :
    godementRowInt F (τQ[F, n] q_w) (ι₀[F, n] ((τQ[F, n] q_w).out * q_y.out, 1)) ↔
      IsIntegralCoset F q_w ∧ IsIntegralCoset F q_y := by
  let z := (τQ[F, n] q_w).out; have hmk : QuotientGroup.mk (s := K[F, n]) z = τQ[F, n] q_w :=
    QuotientGroup.out_eq' _
  conv_lhs => arg 2; rw [← hmk]
  conv_rhs => rw [← QuotientGroup.out_eq' q_y]
  change (∀ i j, ((z⁻¹).val * lowerBlock F (ι₀[F, n] (z * q_y.out, 1))) i j ∈ 𝒪[F]) ↔
    IsIntegralCoset F q_w ∧ q_y.out.val ∈ M𝒪[F, n]
  rw [rowBlock_mul_glDoublingEmbed_mem_iff, mem_integralMatrixSubring_iff,
    show (z⁻¹).val * (z * q_y.out).val = q_y.out.val by rw [← Units.val_mul]; congr 1; group]
  refine and_congr ?_ Iff.rfl
  rw [show q_w = QuotientGroup.mk (τ[F, n] z) by
    change q_w = τQ[F, n] (QuotientGroup.mk z); rw [hmk]; exact ((τQ[F, n]).left_inv q_w).symm]
  change (∀ i j, (z⁻¹).val i j ∈ 𝒪[F]) ↔ (τ[F, n] z).val ∈ M𝒪[F, n]
  rw [mem_integralMatrixSubring_iff]; exact ⟨fun h i j ↦ h j.rev i.rev,
    fun h i j ↦ by simpa [glContraRevAut] using h j.rev i.rev⟩

private abbrev godWt {n : ℕ} (χ₁ χ₂ : ℂˣ) (s : ℂ) (d : ℤ) : ℂ :=
  ((χ₁ : ℂ) * (χ₂ : ℂ)) ^ (-d) * (qF[F] : ℂ) ^ ((d : ℂ) * (2 * s + (n : ℂ)))

private lemma detWt_mul_godWt {n : ℕ} (χ₁ χ₂ : ℂˣ) (s : ℂ) (a c b : ℤ) :
    (χ₁ : ℂ) ^ (a + b + c) * (qF[F] : ℂ) ^ (-((a + b + c : ℤ) : ℂ) * (s + (n : ℂ) / 2)) *
        godWt (n := n) F χ₁ χ₂ s b =
      ((χ₁ : ℂ) ^ a * ((χ₂ : ℂ) ^ b)⁻¹ * (qF[F] : ℂ) ^ (-((a - b : ℤ) : ℂ) * (s + (n : ℂ) / 2))) *
        ((χ₁ : ℂ) ^ c * (qF[F] : ℂ) ^ (-(c : ℂ) * (s + (n : ℂ) / 2))) := by
  have hqne : (qF[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'; dsimp only [godWt]
  rw [zpow_add₀ χ₁.ne_zero, zpow_add₀ χ₁.ne_zero, mul_zpow, _root_.zpow_neg, _root_.zpow_neg]
  have hq : (qF[F] : ℂ) ^ (-((a + b + c : ℤ) : ℂ) * (s + (n : ℂ) / 2)) *
        (qF[F] : ℂ) ^ ((b : ℂ) * (2 * s + (n : ℂ))) =
      (qF[F] : ℂ) ^ (-((a - b : ℤ) : ℂ) * (s + (n : ℂ) / 2)) *
        (qF[F] : ℂ) ^ (-(c : ℂ) * (s + (n : ℂ) / 2)) := by
    rw [← Complex.cpow_add _ _ hqne, ← Complex.cpow_add _ _ hqne]; congr 1; push_cast; ring
  linear_combination ((χ₁ : ℂ) ^ a * (χ₁ : ℂ) ^ c * ((χ₂ : ℂ) ^ b)⁻¹) *
    ((qF[F] : ℂ) ^ (-((a + b + c : ℤ) : ℂ) * (s + (n : ℂ) / 2)) *
      (qF[F] : ℂ) ^ ((b : ℂ) * (2 * s + n)) * mul_inv_cancel₀ (zpow_ne_zero b χ₁.ne_zero) + hq)

/-- The split-place Godement Siegel section $\widetilde{f}_s(h)$ on $\mathrm{GL}_{2n}(F)$. -/
@[expose] def godementSiegelSection {n : ℕ} (χ₁ χ₂ : ℂˣ) (s : ℂ) (h : GL (Fin (n + n)) F) : ℂ :=
  (χ₁ : ℂ) ^ toAdd (normalizedValuation F h.det) *
    (qF[F] : ℂ) ^ (-((toAdd (normalizedValuation F h.det) : ℤ) : ℂ) * (s + (n : ℂ) / 2)) *
    ∑' q : Q[F, n], @ite _ (godementRowInt F q h) (Classical.propDecidable _)
      (((χ₁ : ℂ) * (χ₂ : ℂ)) ^ (-cosetDetVal F q) *
        (qF[F] : ℂ) ^ ((cosetDetVal F q : ℂ) * (2 * s + (n : ℂ)))) 0

/-- Exact evaluation at the identity: `godementSiegelSection F χ₁ χ₂ s 1 = d_n(s, χ₁, χ₂)`. -/
theorem godementSiegelSection_one {n : ℕ} (χ₁ χ₂ : ℂˣ) (s : ℂ)
    (hconv : ∀ j ∈ Finset.range n,
      ‖(χ₁ : ℂ) * (χ₂ : ℂ)‖ * (qF[F] : ℝ) ^ (-(2 * s.re + (j : ℝ) + 1)) < 1) :
    godementSiegelSection F χ₁ χ₂ s (1 : GL (Fin (n + n)) F) =
      splitDoublingGLNormFactor (qF[F]) n χ₁ χ₂ s := by
  classical
  have hqne : (qF[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  let α₀ : Fin n → ℂˣ := fun i ↦ (sqrtResidueCard F) ^ ((n : ℤ) - 1 - 2 * (i : ℤ))
  have hφ_one (g : GL (Fin n) F) : φ[F, α₀] g = 1 := by
    unfold glIwasawaSphericalVec; rw [glBorelModulusSqrt_apply, Units.val_zpow_eq_zpow_val,
      borelModulus_exp_eq]; simp_rw [α₀, Units.val_zpow_eq_zpow_val, ← _root_.zpow_mul]
    rw [prod_zpow univ (sqrtResidueCard F).ne_zero, ← _root_.zpow_add₀ (sqrtResidueCard F).ne_zero,
      show _ + _ = (0 : ℤ) by rw [← sum_add_distrib]; exact sum_eq_zero fun _ _ ↦ by ring,
      zpow_zero]
  have hα₀ (i : Fin n) : (α₀ i : ℂ) * (qF[F] : ℂ) ^ (-(2 * s + (n : ℂ) / 2 + 1 / 2)) =
      (qF[F] : ℂ) ^ (-(2 * s + (i : ℂ) + 1)) := by
    rw [show (α₀ i : ℂ) = (sqrtResidueCard F : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) by simp [α₀],
      sqrtCard_zpow, ← Complex.cpow_add _ _ hqne]; congr 1; push_cast; ring
  have hconv' (i : Fin n) : ‖(α₀ i : ℂ) * ((χ₁ : ℂ) * (χ₂ : ℂ))‖ *
      (qF[F] : ℝ) ^ (-((2 * s + (n : ℂ) / 2).re + 1 / 2)) < 1 := by
    have h := congrArg (fun z ↦ ‖((χ₁ : ℂ) * (χ₂ : ℂ)) * z‖) (hα₀ i)
    simp only [norm_mul, norm_qpow_neg (Finite.card_pos (α := 𝓀[F]))] at h
    rw [show (2 * s + (n : ℂ) / 2 + 1 / 2).re = (2 * s + (n : ℂ) / 2).re + 1 / 2 by simp,
      show (2 * s + (i : ℂ) + 1).re = 2 * s.re + (i : ℝ) + 1 by simp] at h
    have heq : ‖(α₀ i : ℂ) * ((χ₁ : ℂ) * (χ₂ : ℂ))‖ *
        (qF[F] : ℝ) ^ (-((2 * s + (n : ℂ) / 2).re + 1 / 2)) =
        ‖(χ₁ : ℂ) * (χ₂ : ℂ)‖ * (qF[F] : ℝ) ^ (-(2 * s.re + (i : ℝ) + 1)) := by
      rw [norm_mul, norm_mul]; linear_combination h
    exact heq.symm ▸ hconv (i : ℕ) (mem_range.mpr i.isLt)
  have hmain := hasSum_sphVec F α₀ ((χ₁ : ℂ) * (χ₂ : ℂ)) (2 * s + (n : ℂ) / 2) hconv'
  unfold godementSiegelSection; simp only [map_one, toAdd_one, zpow_zero, Int.cast_zero, neg_zero,
    zero_mul, Complex.cpow_zero, mul_one, one_mul]
  rw [← (τQ[F, n]).tsum_eq, show splitDoublingGLNormFactor (qF[F]) n χ₁ χ₂ s =
      splitDoublingGLStandardLFactor (qF[F]) (fun i ↦ (α₀ i : ℂ)) ((χ₁ : ℂ) * (χ₂ : ℂ))
        (2 * s + (n : ℂ) / 2 + 1 / 2) by
      rw [splitDoublingGLNormFactor, splitDoublingGLStandardLFactor, ← Fin.prod_univ_eq_prod_range]
      exact prod_congr rfl fun i _ ↦ congrArg Inv.inv (congrArg (1 - ·)
        (by linear_combination ((χ₁ : ℂ) * (χ₂ : ℂ)) * (hα₀ i).symm)), ← hmain.2.tsum_eq]
  refine tsum_congr fun q ↦ QuotientGroup.induction_on q fun y ↦ ?_
  have hrow : godementRowInt F (τQ[F, n] (QuotientGroup.mk y)) 1 ↔
      IsIntegralCoset F (QuotientGroup.mk y) := by
    have h1 := rowBlock_mul_glDoublingEmbed_mem_iff F (𝒪[F] : Subring F) (τ[F, n] y)⁻¹ 1
    rw [show ι₀[F, n] (1, 1) = 1 from map_one _] at h1
    change (∀ i j, (((τ[F, n] y)⁻¹).val * lowerBlock F (1 : GL (Fin (n + n)) F)) i j ∈ 𝒪[F]) ↔
      y.val ∈ M𝒪[F, n]
    rw [h1, mem_integralMatrixSubring_iff]; simp only [Units.val_one, Matrix.mul_one, and_self]
    exact ⟨fun h i j ↦ by simpa [glContraRevAut] using h j.rev i.rev,
      fun h i j ↦ h j.rev i.rev⟩
  by_cases hy : IsIntegralCoset F (QuotientGroup.mk y)
  · simp only [hrow.mpr hy, hy, ↓reduceIte, cosetDetVal_rev, neg_neg, Int.cast_neg, neg_mul,
      hφ_one, one_mul, detWt]; congr 2; ring
  · simp only [show ¬ godementRowInt F (τQ[F, n] (QuotientGroup.mk y)) 1 from
      fun h ↦ hy (hrow.mp h), hy, ↓reduceIte]

/-- Global Godement--Siegel identity: `\widetilde{f}_s(h) = d_n(s, χ₁, χ₂) f_s^\circ(h)`. -/
theorem godementSiegelSection_eq_normFactor_mul_spherical {n : ℕ} (χ₁ χ₂ : ℂˣ) (s : ℂ)
    (hconv : ∀ j ∈ Finset.range n,
      ‖(χ₁ : ℂ) * (χ₂ : ℂ)‖ * (qF[F] : ℝ) ^ (-(2 * s.re + (j : ℝ) + 1)) < 1)
    (h : GL (Fin (n + n)) F) : godementSiegelSection F χ₁ χ₂ s h =
      splitDoublingGLNormFactor (qF[F]) n χ₁ χ₂ s *
        splitDoublingGLSphericalSection F χ₁ χ₂ s h := by
  classical
  have hqne : (qF[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  rw [← godementSiegelSection_one F χ₁ χ₂ s hconv]
  refine eq_mul_splitDoublingGLSphericalSection F χ₁ χ₂ s (godementSiegelSection F χ₁ χ₂ s)
    (fun b h' ↦ ?_) (fun h' k ↦ ?_) h
  · let Dmat : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ b.1.val (iR i) (iR j)
    have hD_up : Dmat.IsUpperTriangular := fun i j hji ↦ mem_B.mp b.2 (Fin.lt_def.mpr (by
      have hlt : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp hji; simp; omega))
    let D : GL (Fin n) F := nonsingInvUnit Dmat (by
      rw [det_of_isUpperTriangular hD_up]
      exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ ↦ by
        change b.1.val (iR i) (iR i) ≠ 0; rw [← diag_apply_val b]; exact (diag b _).ne_zero))
    have hvD_eq : toAdd (normalizedValuation F D.det) =
        ∑ i : Fin n, toAdd (coweightHom F (n + n) b) (iR i) := by
      rw [show D.det = ∏ i : Fin n, diag b (iR i) from Units.ext (by
        change Dmat.det = (Units.coeHom F) (∏ i, _); rw [det_of_isUpperTriangular hD_up, map_prod]
        exact prod_congr rfl fun i _ ↦ (diag_apply_val b _).symm), map_prod, toAdd_prod]
      simp [coweightHom_apply]
    have hlb : lowerBlock F (b.1 * h') = D.val * lowerBlock F h' := Matrix.ext fun i j ↦ by
      change (b.1.val * h'.val) (iR i) j = _
      rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
        sum_eq_zero fun m _ ↦ by rw [mem_B.mp b.2 (Fin.lt_def.mpr (by simp; omega)), zero_mul],
        zero_add]; rfl
    let eD : (Q[F, n]) ≃ (Q[F, n]) := MulAction.toPerm D
    have hrow_eq (q : Q[F, n]) : godementRowInt F (eD q) (b.1 * h') ↔ godementRowInt F q h' :=
      QuotientGroup.induction_on q fun z ↦ by
        change (∀ i j, ((D * z).inv * lowerBlock F (b.1 * h')) i j ∈ 𝒪[F]) ↔
          (∀ i j, (z.inv * lowerBlock F h') i j ∈ 𝒪[F])
        rw [hlb, ← Matrix.mul_assoc,
          show (D * z).inv * D.val = z.inv from congrArg Units.val (by group : (D * z)⁻¹ * D = z⁻¹)]
    set vA := ∑ i : Fin n, toAdd (coweightHom F (n + n) b) (iL i)
    set vD := ∑ i : Fin n, toAdd (coweightHom F (n + n) b) (iR i)
    set vh := toAdd (normalizedValuation F h'.det)
    have hdet_bh : toAdd (normalizedValuation F (b.1 * h').det) = vA + vD + vh := by
      rw [map_mul, map_mul, toAdd_mul, ← sum_coweight, coweight_upper F b.2,
        ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have hgw (d : ℤ) : godWt (n := n) F χ₁ χ₂ s (vD + d) =
        godWt (n := n) F χ₁ χ₂ s vD * godWt (n := n) F χ₁ χ₂ s d := by
      dsimp only [godWt]; rw [neg_add, zpow_add₀ (mul_ne_zero χ₁.ne_zero χ₂.ne_zero),
        Int.cast_add, add_mul, Complex.cpow_add _ _ hqne]; ring
    unfold godementSiegelSection splitDoublingGLSphericalSection
    rw [coweight_upper F b.2, ← eD.tsum_eq, hdet_bh,
      tsum_congr fun q ↦ (show (if godementRowInt F (eD q) (b.1 * h') then
          godWt (n := n) F χ₁ χ₂ s (cosetDetVal F (eD q)) else 0) = godWt (n := n) F χ₁ χ₂ s vD *
          if godementRowInt F q h' then godWt (n := n) F χ₁ χ₂ s (cosetDetVal F q) else 0 by
        rw [hrow_eq, show cosetDetVal F (eD q) = vD + cosetDetVal F q by
          change cosetDetVal F (D • q) = _; rw [cosetDetVal_smul, hvD_eq], hgw]
        split_ifs <;> ring),
      tsum_mul_left, ← mul_assoc, detWt_mul_godWt F χ₁ χ₂ s vA vh vD, mul_assoc]
  · unfold godementSiegelSection
    rw [show toAdd (normalizedValuation F (h' * k.1).det) = toAdd (normalizedValuation F h'.det) by
      rw [map_mul, map_mul, toAdd_mul, det_val_K F k.2, add_zero]]
    congr 1; exact tsum_congr fun q ↦ by simp_rw [rowInt_mul_K F q h' k.2]
end HermiteAndGodement
local notation "τQ[" F ", " n "]" => glContraRevCosetEquiv F n
local notation "φ[" F ", " α "]" => glIwasawaSphericalVec F α
section ZonalSphericalAndDoublingZeta
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private abbrev conjStab (n : ℕ) (g : GL (Fin n) F) : Subgroup K[F, n] :=
  (K[F, n].comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf K[F, n]

private lemma isOpen_conjStab (n : ℕ) (g : GL (Fin n) F) : IsOpen (conjStab F n g : Set K[F, n]) :=
  (isOpen_integralSubgroup n).preimage
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)

private lemma fin_quot_K {n : ℕ} (H : Subgroup K[F, n])
    (hH : IsOpen (H : Set K[F, n])) : Finite (K[F, n] ⧸ H) := by
  let U : (K[F, n] ⧸ H) → Set K[F, n] := fun q ↦ (fun k : K[F, n] ↦ q.out⁻¹ * k) ⁻¹' (H : Set _)
  have hU (q : K[F, n] ⧸ H) : IsOpen (U q) := hH.preimage (f := fun k : K[F, n] ↦ q.out⁻¹ * k)
    (continuous_induced_rng.mpr
      (continuous_const.mul continuous_subtype_val : Continuous fun k : K[F, n] ↦ q.out⁻¹.1 * k.1))
  obtain ⟨s, hs⟩ := (isCompact_iff_compactSpace.mp (isCompact_integralSubgroup n)).isCompact_univ
    |>.elim_finite_subcover U hU fun k _ ↦ Set.mem_iUnion.mpr ⟨QuotientGroup.mk k,
      QuotientGroup.leftRel_apply.mp (Quotient.exact' (QuotientGroup.out_eq' _))⟩
  refine Set.finite_univ_iff.mp (s.finite_toSet.subset fun q _ ↦ ?_)
  obtain ⟨r, hr, hmem⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ q.out))
  exact (QuotientGroup.out_eq' r ▸ QuotientGroup.out_eq' q ▸
    Quotient.sound' (QuotientGroup.leftRel_apply.mpr hmem) : r = q) ▸ hr

/-- The zonal spherical function $\Phi_\alpha(g) = \int_{K_F} \varphi_\alpha(k g)\,dk$. -/
@[expose] def glSphericalMatrixCoeff {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) F) : ℂ :=
  (Nat.card (K[F, n] ⧸ (K[F, n].comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf K[F, n]) : ℂ)⁻¹ *
    ∑' q : K[F, n] ⧸ (K[F, n].comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf K[F, n],
      glIwasawaSphericalVec F α (q.out.1 * g)
local notation "Φ[" F ", " α "]" => glSphericalMatrixCoeff F α
private lemma sphVec_conjStab {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) F)
    {k₁ k₂ : K[F, n]} (h : k₁⁻¹ * k₂ ∈ conjStab F n g) :
    φ[F, α] (k₂.1 * g) = φ[F, α] (k₁.1 * g) := by
  have hK : g⁻¹ * (k₁⁻¹ * k₂).1 * g ∈ K[F, n] := h
  rw [show k₂.1 * g = (k₁.1 * g) * (g⁻¹ * (k₁⁻¹ * k₂).1 * g) by
    change k₂.1 * g = (k₁.1 * g) * (g⁻¹ * (k₁.1⁻¹ * k₂.1) * g); group]; exact sphVec_mul_K F α _ hK

private lemma coeff_avg_le {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) F)
    {H : Subgroup K[F, n]} (hHle : H ≤ conjStab F n g) (hHfin : Finite (K[F, n] ⧸ H)) :
    Φ[F, α] g = (Nat.card (K[F, n] ⧸ H) : ℂ)⁻¹ * ∑' q : K[F, n] ⧸ H, φ[F, α] (q.out.1 * g) := by
  let M := conjStab F n g; let F₀ := M ⧸ H.subgroupOf M
  let e : (K[F, n] ⧸ M) × F₀ ≃ (K[F, n] ⧸ H) := (Subgroup.quotientEquivProdOfLE hHle).symm
  have hMfin := fin_quot_K F M (isOpen_conjStab F n g)
  have hFfin : Finite F₀ := @Finite.of_injective _ _ (@Finite.of_equiv _ _ hHfin e.symm)
    (fun x ↦ (QuotientGroup.mk (1 : K[F, n]), x)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hval (m : K[F, n] ⧸ M) (x : F₀) :
      φ[F, α] ((e (m, x)).out.1 * g) = φ[F, α] (m.out.1 * g) := by
    induction x using QuotientGroup.induction_on with | H u =>
    have h1 : (m.out * u.1)⁻¹ * (e (m, QuotientGroup.mk u)).out ∈ H :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact' (QuotientGroup.out_eq' _).symm)
    exact sphVec_conjStab F α g (by simpa [mul_assoc] using Subgroup.mul_mem _ u.2 (hHle h1))
  unfold glSphericalMatrixCoeff; rw [← e.tsum_eq]
  cases @nonempty_fintype _ hMfin with | intro _ =>
  cases @nonempty_fintype _ hFfin with | intro _ =>
  rw [tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [hval, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← Nat.card_eq_fintype_card,
    Nat.card_congr e.symm, Nat.card_prod, Nat.cast_mul, mul_inv]
  have hFne : (Nat.card F₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  dsimp only [M]; field_simp [hFne]

/-- Normalization `Φ_α(1) = 1` of the zonal spherical function. -/
@[scoped simp] theorem glSphericalMatrixCoeff_one {n : ℕ} (α : Fin n → ℂˣ) :
    glSphericalMatrixCoeff F α (1 : GL (Fin n) F) = 1 := by
  have hfin := fin_quot_K F _ (isOpen_conjStab F n 1); unfold glSphericalMatrixCoeff
  simp_rw [show ∀ q : K[F, n] ⧸ conjStab F n 1, φ[F, α] (q.out.1 * 1) = 1 from fun q ↦ by
    rw [mul_one, ← one_mul q.out.1, sphVec_mul_K F α 1 q.out.2, sphVec_one]]
  rw [(hasSum_const_of_finite hfin (1 : ℂ)).tsum_eq, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (@Finite.card_pos _ hfin ⟨QuotientGroup.mk 1⟩).ne')]

private lemma coeff_eq_of_K_equiv {n : ℕ} {α β : Fin n → ℂˣ} {g₁ g₂ : GL (Fin n) F}
    (f : K[F, n] ≃ K[F, n]) (hstab : ∀ u₁ u₂ : K[F, n],
      u₁⁻¹ * u₂ ∈ conjStab F n g₁ ↔ (f u₁)⁻¹ * f u₂ ∈ conjStab F n g₂)
    (hval : ∀ u : K[F, n], φ[F, α] (u.1 * g₁) = φ[F, β] ((f u).1 * g₂)) :
    Φ[F, α] g₁ = Φ[F, β] g₂ := by
  let e : (K[F, n] ⧸ conjStab F n g₁) ≃ (K[F, n] ⧸ conjStab F n g₂) :=
    ⟨fun q ↦ Quotient.liftOn' q (fun u ↦ QuotientGroup.mk (f u)) fun _ _ h ↦ Quotient.sound'
        (QuotientGroup.leftRel_apply.mpr ((hstab _ _).mp (QuotientGroup.leftRel_apply.mp h))),
     fun q ↦ Quotient.liftOn' q (fun u ↦ QuotientGroup.mk (f.symm u)) fun _ _ h ↦ Quotient.sound'
        (QuotientGroup.leftRel_apply.mpr ((hstab _ _).mpr (by
          simpa using QuotientGroup.leftRel_apply.mp h))),
     fun q ↦ QuotientGroup.induction_on q fun u ↦ congrArg QuotientGroup.mk (f.left_inv u),
     fun q ↦ QuotientGroup.induction_on q fun u ↦ congrArg QuotientGroup.mk (f.right_inv u)⟩
  unfold glSphericalMatrixCoeff; rw [Nat.card_congr e, ← e.tsum_eq]; congr 1
  exact tsum_congr fun q ↦ by
    rw [sphVec_conjStab F β g₂ (out_rel_mem (congrArg e (QuotientGroup.out_eq' q))), hval]

/-- Bi-$K_F$-invariance `Φ_α(k₁ * g * k₂) = Φ_α(g)` of the zonal spherical function. -/
theorem glSphericalMatrixCoeff_bi_K {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) F)
    {k₁ k₂ : GL (Fin n) F} (hk₁ : k₁ ∈ K[F, n]) (hk₂ : k₂ ∈ K[F, n]) :
    glSphericalMatrixCoeff F α (k₁ * g * k₂) = glSphericalMatrixCoeff F α g :=
  coeff_eq_of_K_equiv F (Equiv.mulRight (⟨k₁, hk₁⟩ : K[F, n])) (fun u₁ u₂ ↦ by
    set x := g⁻¹ * ((u₁ * ⟨k₁, hk₁⟩)⁻¹ * (u₂ * ⟨k₁, hk₁⟩)).1 * g
    change (k₁ * g * k₂)⁻¹ * (u₁⁻¹ * u₂).1 * (k₁ * g * k₂) ∈ K[F, n] ↔ x ∈ K[F, n]
    rw [show (k₁ * g * k₂)⁻¹ * (u₁⁻¹ * u₂).1 * (k₁ * g * k₂) = k₂⁻¹ * x * k₂ by
      simp only [x, Subgroup.coe_mul, InvMemClass.coe_inv]; group]
    exact ⟨fun h ↦ (show k₂ * (k₂⁻¹ * x * k₂) * k₂⁻¹ = x by group) ▸
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hk₂ h) (Subgroup.inv_mem _ hk₂),
      fun h ↦ Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hk₂) h) hk₂⟩)
    (fun u ↦ (show (u.1 * k₁ * g) * k₂ = u.1 * (k₁ * g * k₂) by group) ▸ sphVec_mul_K F α _ hk₂)

private lemma coeff_rev {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) F) :
    Φ[F, α] (τ[F, n] g) = Φ[F, fun i ↦ (α i.rev)⁻¹] g := by
  have hτ (x : GL (Fin n) F) : τ[F, n] (τ[F, n] x) = x := (τ[F, n]).left_inv x
  let τK : K[F, n] ≃ K[F, n] := ⟨fun u ↦ ⟨τ[F, n] u.1, (glContraRevAut_mem_K_iff F u.1).mpr u.2⟩,
    fun u ↦ ⟨τ[F, n] u.1, (glContraRevAut_mem_K_iff F u.1).mpr u.2⟩,
    fun u ↦ Subtype.ext (hτ u.1), fun u ↦ Subtype.ext (hτ u.1)⟩
  refine coeff_eq_of_K_equiv F τK (fun u₁ u₂ ↦ ?_) (fun u ↦
    (show τ[F, n] (τ[F, n] u.1 * g) = u.1 * τ[F, n] g by rw [map_mul, hτ]) ▸ sphVec_rev F α _)
  change (τ[F, n] g)⁻¹ * (u₁⁻¹ * u₂).1 * τ[F, n] g ∈ K[F, n] ↔
    g⁻¹ * ((τK u₁)⁻¹ * τK u₂).1 * g ∈ K[F, n]
  rw [← glContraRevAut_mem_K_iff F (g⁻¹ * ((τK u₁)⁻¹ * τK u₂).1 * g),
    show τ[F, n] (g⁻¹ * ((τK u₁)⁻¹ * τK u₂).1 * g) = (τ[F, n] g)⁻¹ * (u₁⁻¹ * u₂).1 * τ[F, n] g by
      simp only [τK, Equiv.coe_fn_mk, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv, hτ]]

private lemma coeff_rev_out {n : ℕ} (α : Fin n → ℂˣ) (q : Q[F, n]) :
    Φ[F, α] (τQ[F, n] q).out = Φ[F, fun i ↦ (α i.rev)⁻¹] q.out := by
  have hk : (τ[F, n] q.out)⁻¹ * (τQ[F, n] q).out ∈ K[F, n] := out_rel_mem (by
    change τQ[F, n] (QuotientGroup.mk q.out) = _; rw [QuotientGroup.out_eq' q])
  rw [show (τQ[F, n] q).out = 1 * τ[F, n] q.out * ((τ[F, n] q.out)⁻¹ * (τQ[F, n] q).out) by group,
    glSphericalMatrixCoeff_bi_K F _ _ (Subgroup.one_mem _) hk, coeff_rev]

private lemma norm_coeff_le {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) F) :
    ‖Φ[F, α] g‖ ≤ (Φ[F, absSatake α] g).re ∧ 0 ≤ (Φ[F, absSatake α] g).re ∧
      (Φ[F, absSatake α] g).im = 0 := by
  have hfin := fin_quot_K F _ (isOpen_conjStab F n g); unfold glSphericalMatrixCoeff
  cases @nonempty_fintype _ hfin with | intro _ =>
  rw [tsum_fintype, tsum_fintype]; simp_rw [sphVec_abs, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact ⟨by rw [Complex.ofReal_re, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity),
    Complex.ofReal_re _ ▸ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _),
    Complex.ofReal_im _⟩

private abbrev integralShell (n m : ℕ) :=
  { q : Q[F, n] // IsIntegralCoset F q ∧ cosetDetVal F q = (m : ℤ) }

private lemma fin_shell (n m : ℕ) : Finite (integralShell F n m) := by
  let Fib (a : Fin n → Fin (m + 1)) := { q : Q[F, n] //
    IsIntegralCoset F q ∧ glCosetCoweight F q = ofAdd (fun i ↦ ((a i : ℕ) : ℤ)) }
  have : ∀ a : Fin n → Fin (m + 1), Finite (Fib a) :=
    fun a ↦ (natCard_integralCosetFiber F (fun i ↦ (a i : ℕ))).1
  exact @Finite.of_injective _ _ inferInstance (fun ⟨q, hq, hdet⟩ ↦ ⟨fun i ↦
    ⟨(toAdd (glCosetCoweight F q) i).toNat, Nat.lt_succ_of_le (by
      have hsum : ∑ j : Fin n, (toAdd (glCosetCoweight F q) j).toNat = m := by
        zify; rw [← hdet, ← sum_cosetCoweight]
        exact sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (cosetCoweight_nonneg F hq j)
      exact hsum ▸ single_le_sum (f := fun j ↦ (toAdd (glCosetCoweight F q) j).toNat)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ i))⟩,
    ⟨q, hq, by ext1; ext i; exact (Int.toNat_of_nonneg (cosetCoweight_nonneg F hq i)).symm⟩⟩ :
    integralShell F n m → Σ a : Fin n → Fin (m + 1), Fib a) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦
    Subtype.ext (congrArg (fun x : Σ a : Fin n → Fin (m + 1), Fib a ↦ x.2.1) h)

private lemma shell_eigen {n : ℕ} (α : Fin n → ℂˣ) (z : GL (Fin n) F) (m : ℕ) :
    (∑' q : integralShell F n m, Φ[F, α] (z * q.1.out)) =
      Φ[F, α] z * ∑' q : integralShell F n m, φ[F, α] q.1.out := by
  have hSfin := fin_shell F n m
  let H := conjStab F n z ⊓ ⨅ q : integralShell F n m, conjStab F n (z * q.1.out)
  have hHfin := fin_quot_K F H ((isOpen_conjStab F n z).inter (by
    change IsOpen ((⨅ q : integralShell F n m,
      conjStab F n (z * q.1.out) : Subgroup K[F, n]) : Set K[F, n])
    rw [Subgroup.coe_iInf]; have : Finite (integralShell F n m) := hSfin
    exact isOpen_iInter_of_finite fun q ↦ isOpen_conjStab F n (z * q.1.out)))
  simp_rw [fun q : integralShell F n m ↦
    coeff_avg_le F α (z * q.1.out) (inf_le_right.trans (iInf_le _ q)) hHfin]
  rw [coeff_avg_le F α z inf_le_left hHfin]
  cases @nonempty_fintype _ hSfin with | intro _ =>
  cases @nonempty_fintype _ hHfin with | intro _ =>
  simp_rw [tsum_fintype, ← mul_sum]; rw [mul_assoc]; congr 1
  rw [sum_comm, sum_mul]; refine sum_congr rfl fun k _ ↦ ?_
  obtain ⟨b, hb, u, hu, hbu⟩ := exists_iwasawa_upper F n (k.out.1 * z)
  have hact (v : GL (Fin n) F) (hv : v ∈ K[F, n]) (q : integralShell F n m) :
      IsIntegralCoset F (v • q.1) ∧ cosetDetVal F (v • q.1) = (m : ℤ) :=
    ⟨QuotientGroup.induction_on q.1 (fun _ hy ↦
        (M𝒪[F, n]).mul_mem (mem_integralMatrixSubring_iff.mpr hv.1) hy) q.2.1,
      by rw [cosetDetVal_smul, det_val_K F hv, zero_add, q.2.2]⟩
  let eU : integralShell F n m ≃ integralShell F n m :=
    ⟨fun q ↦ ⟨u • q.1, hact u hu q⟩, fun q ↦ ⟨u⁻¹ • q.1, hact u⁻¹ (Subgroup.inv_mem _ hu) q⟩,
      fun _ ↦ Subtype.ext (inv_smul_smul u _), fun _ ↦ Subtype.ext (smul_inv_smul u _)⟩
  rw [mul_sum, ← Fintype.sum_equiv eU _ (fun q ↦ φ[F, α] (k.out.1 * z) * φ[F, α] q.1.out)
    fun q ↦ ?_]
  have hk' : (eU q).1.out⁻¹ * (u * q.1.out) ∈ K[F, n] := by
    simpa [eU] using Subgroup.inv_mem _ (out_smul_rel u q.1)
  rw [← mul_assoc, hbu, mul_assoc, show u * q.1.out = (eU q).1.out * ((eU q).1.out⁻¹ *
    (u * q.1.out)) by group, ← mul_assoc, sphVec_mul_K F α _ hk', sphVec_mul_upper F α ⟨b, hb⟩ _,
    sphVec_mul_K F α b hu]

private lemma hasSum_coeff {n : ℕ} [DecidablePred (IsIntegralCoset F (n := n))]
    (α : Fin n → ℂˣ) (χ s : ℂ) (z : GL (Fin n) F)
    (hconv : ∀ i : Fin n, ‖(α i : ℂ) * χ‖ * (qF[F] : ℝ) ^ (-(s.re + 1 / 2)) < 1) :
    let f : (Q[F, n]) → ℂ := fun q ↦
      if IsIntegralCoset F q then Φ[F, α] (z * q.out) * detWt F χ s q else 0
    Summable (fun q ↦ ‖f q‖) ∧ HasSum f
      (Φ[F, α] z * splitDoublingGLStandardLFactor (qF[F]) (fun i ↦ (α i : ℂ)) χ (s + 1 / 2)) ∧
      (∑' q, ‖f q‖) ≤ (Φ[F, absSatake α] z).re * ∑' q : Q[F, n],
        if IsIntegralCoset F q then ‖φ[F, α] q.out * detWt F χ s q‖ else 0 := by
  intro f; have hvec := hasSum_sphVec F α χ s hconv
  let S_int := { q : Q[F, n] // IsIntegralCoset F q }
  let Fg (q : S_int) : ℂ := Φ[F, α] (z * q.1.out) * detWt F χ s q.1
  let Fv (q : S_int) : ℂ := φ[F, α] q.1.out * detWt F χ s q.1
  let deg : S_int → ℕ := fun q ↦ (cosetDetVal F q.1).toNat
  have hdet_nn (q : S_int) : 0 ≤ cosetDetVal F q.1 := by
    rw [← sum_cosetCoweight]; exact sum_nonneg fun i _ ↦ cosetCoweight_nonneg F q.2 i
  let eShell (m : ℕ) : { q : S_int // deg q = m } ≃ integralShell F n m :=
    ⟨fun ⟨⟨q, hq⟩, hm⟩ ↦ ⟨q, hq, by rw [← hm, Int.toNat_of_nonneg (hdet_nn ⟨q, hq⟩)]⟩,
     fun ⟨q, hq, hm⟩ ↦ ⟨⟨q, hq⟩, by dsimp [deg]; rw [hm, Int.toNat_natCast]⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  let eS : (Σ m : ℕ, integralShell F n m) ≃ S_int :=
    (Equiv.sigmaCongrRight fun m ↦ (eShell m).symm).trans (Equiv.sigmaFiberEquiv deg)
  let wt (m : ℕ) : ℂ := χ ^ (m : ℤ) * (qF[F] : ℂ) ^ (-(m : ℂ) * (s + (n : ℂ) / 2))
  have hwt (m : ℕ) (q : integralShell F n m) : detWt F χ s q.1 = wt m := by
    dsimp only [detWt, wt]; simp only [q.2.2, Int.cast_natCast]
  have hShS {β : Type} [AddCommMonoid β] [TopologicalSpace β] (m : ℕ)
      (g : integralShell F n m → β) : Summable g := by
    cases @nonempty_fintype _ (fin_shell F n m) with | intro _ => exact (hasSum_fintype _).summable
  have hfv_sig_n : Summable (fun x : Σ m : ℕ, integralShell F n m ↦ ‖Fv (eS x)‖) :=
    (eS.summable_iff (f := fun q ↦ ‖Fv q‖)).mpr
      ((hvec.1.comp_injective Subtype.val_injective).congr fun q ↦
        congrArg norm (by simp only [q.2, ↓reduceIte]; rfl))
  have hfv_m_n := ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp hfv_sig_n).2
  have hsh_maj (m : ℕ) : (∑' q : integralShell F n m, ‖Fg (eS ⟨m, q⟩)‖) ≤
      (Φ[F, absSatake α] z).re * ∑' q : integralShell F n m, ‖Fv (eS ⟨m, q⟩)‖ := by
    have heig := congrArg Complex.re (shell_eigen F (absSatake α) z m)
    cases @nonempty_fintype _ (fin_shell F n m) with | intro _ =>
    simp_rw [tsum_fintype] at heig ⊢
    rw [Complex.re_sum, Complex.mul_re, (norm_coeff_le F α z).2.2, zero_mul, sub_zero,
      Complex.re_sum] at heig; simp_rw [sphVec_abs, Complex.ofReal_re] at heig
    change (∑ q : integralShell F n m, ‖Φ[F, α] (z * q.1.out) * detWt F χ s q.1‖) ≤
      _ * ∑ q : integralShell F n m, ‖φ[F, α] q.1.out * detWt F χ s q.1‖
    simp_rw [hwt, norm_mul, ← sum_mul]
    have hle := sum_le_sum (s := univ) fun (q : integralShell F n m) _ ↦
      (norm_coeff_le F α (z * q.1.out)).1
    rw [heig] at hle; exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq (by ring)
  have hf_sig_n : Summable (fun x : Σ m : ℕ, integralShell F n m ↦ ‖Fg (eS x)‖) :=
    (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun m ↦ hShS m _,
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hsh_maj
        (hfv_m_n.mul_left _)⟩
  have hfs := Summable.of_norm hf_sig_n; have hfvs := Summable.of_norm hfv_sig_n
  have htsum_eq : (∑' x : Σ m : ℕ, integralShell F n m, Fg (eS x)) =
      Φ[F, α] z * splitDoublingGLStandardLFactor (qF[F]) (fun i ↦ (α i : ℂ)) χ (s + 1 / 2) := by
    rw [hfs.tsum_sigma' (fun m ↦ hShS m _), ← hvec.2.tsum_eq, tsum_ite_eq, ← eS.tsum_eq Fv,
      hfvs.tsum_sigma' (fun m ↦ hShS m _), ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    change (∑' q : integralShell F n m, Φ[F, α] (z * q.1.out) * detWt F χ s q.1) =
      _ * ∑' q : integralShell F n m, φ[F, α] q.1.out * detWt F χ s q.1
    simp_rw [hwt, tsum_mul_right, shell_eigen]; ring
  have hpair := summable_hasSum_of_ite (P := IsIntegralCoset F) (g := fun q ↦ Φ[F, α] (z * q.out) *
      detWt F χ s q) ((eS.summable_iff (f := fun q ↦ ‖Fg q‖)).mp hf_sig_n)
    (htsum_eq ▸ (eS.hasSum_iff (f := Fg)).mp hfs.hasSum)
  refine ⟨hpair.1, hpair.2, ?_⟩; simp_rw [f, apply_ite norm, norm_zero, tsum_ite_eq]
  rw [← eS.tsum_eq (fun q ↦ ‖Fg q‖), ← eS.tsum_eq (fun q ↦ ‖Fv q‖), hf_sig_n.tsum_sigma'
    (fun m ↦ hShS m _), hfv_sig_n.tsum_sigma' (fun m ↦ hShS m _), ← tsum_mul_left]
  exact Summable.tsum_le_tsum hsh_maj ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp
    hf_sig_n).2 (hfv_m_n.mul_left _)

/-- Split-place unramified $\mathrm{GL}_n$ doubling local zeta integral
$Z_v(s, \Phi_\alpha, f_s^\circ) = \sum_{g K_F} \Phi_\alpha(g)\,f_s^\circ(\iota_0(g, 1))$. -/
@[expose] def unramifiedDoublingGLZeta {n : ℕ} (α : Fin n → ℂˣ) (χ₁ χ₂ : ℂˣ) (s : ℂ) : ℂ :=
  ∑' q : Q[F, n], glSphericalMatrixCoeff F α q.out *
    splitDoublingGLSphericalSection F χ₁ χ₂ s (glDoublingEmbed F n (q.out, 1))

/-- **Explicit Split-Place Unramified $\mathrm{GL}_n$ Doubling Local Zeta Evaluation**
(Piatetski-Shapiro--Rallis 1987, J.-S. Li 1992, S. Yamana 2014): in the sharp convergence domain,
$Z_v(s, \Phi_\alpha, f_s^\circ) = L_v(s + 1/2, \pi_v \times \chi_v) / d_n(s, \chi_v)$. -/
theorem unramifiedDoublingGL_eq_Lfactor_ratio {n : ℕ} (α : Fin n → ℂˣ) (χ₁ χ₂ : ℂˣ) (s : ℂ)
    (hconv₁ : ∀ i : Fin n, ‖(α i : ℂ) * (χ₁ : ℂ)‖ * (qF[F] : ℝ) ^ (-(s.re + 1 / 2)) < 1)
    (hconv₂ : ∀ i : Fin n, ‖((α i)⁻¹ : ℂ) * (χ₂ : ℂ)‖ * (qF[F] : ℝ) ^ (-(s.re + 1 / 2)) < 1) :
    Summable (fun q : Q[F, n] ↦ ‖glSphericalMatrixCoeff F α q.out *
        splitDoublingGLSphericalSection F χ₁ χ₂ s (glDoublingEmbed F n (q.out, 1))‖) ∧
      unramifiedDoublingGLZeta F α χ₁ χ₂ s =
        splitDoublingGLCombinedLFactor (qF[F]) α χ₁ χ₂ (s + 1 / 2) /
          splitDoublingGLNormFactor (qF[F]) n χ₁ χ₂ s := by
  classical
  have hconv_d : ∀ j ∈ Finset.range n,
      ‖(χ₁ : ℂ) * (χ₂ : ℂ)‖ * (qF[F] : ℝ) ^ (-(2 * s.re + (j : ℝ) + 1)) < 1 :=
    fun _ hj ↦ norm_factor_contraction_of_Lfactor_conv Finite.card_pos α χ₁ χ₂ s hconv₁ hconv₂ hj
  have hd_ne := splitDoublingGLNormFactor_ne_zero Finite.card_pos χ₁ χ₂ s hconv_d; let Q := Q[F, n]
  let term : Q × Q → ℂ := fun ⟨q_z, q_g⟩ ↦
    if godementRowInt F q_z (ι₀[F, n] (q_g.out, 1)) then
      Φ[F, α] q_g.out * detWt F χ₁ s q_g * godWt (n := n) F χ₁ χ₂ s (cosetDetVal F q_z) else 0
  have hτ_inv (q : Q) : τQ[F, n] (τQ[F, n] q) = q := (τQ[F, n]).left_inv q
  let eZG : Q × Q ≃ Q × Q := ⟨fun ⟨q_w, q_y⟩ ↦ (τQ[F, n] q_w, (τQ[F, n] q_w).out • q_y),
    fun ⟨q_z, q_g⟩ ↦ (τQ[F, n] q_z, q_z.out⁻¹ • q_g),
    fun ⟨q_w, _⟩ ↦ Prod.ext (hτ_inv q_w) (inv_smul_smul _ _),
    fun ⟨q_z, _⟩ ↦ Prod.ext (hτ_inv q_z) (by dsimp only; rw [hτ_inv q_z, smul_inv_smul])⟩
  have hterm_eZG (q_w q_y : Q) : term (eZG (q_w, q_y)) =
      (if IsIntegralCoset F q_w then detWt F χ₂ s q_w else 0) * (if IsIntegralCoset F q_y then
        Φ[F, α] ((τQ[F, n] q_w).out * q_y.out) * detWt F χ₁ s q_y else 0) := by
    let z := (τQ[F, n] q_w).out; have hk_zy := out_smul_rel z q_y
    have hPhi : Φ[F, α] (z • q_y).out = Φ[F, α] (z * q_y.out) := by
      rw [show (z • q_y).out = 1 * (z * q_y.out) * ((z * q_y.out)⁻¹ * (z • q_y).out) by group]
      exact glSphericalMatrixCoeff_bi_K F α _ (Subgroup.one_mem _) hk_zy
    have hrow : godementRowInt F (τQ[F, n] q_w) (ι₀[F, n] ((z • q_y).out, 1)) ↔
        IsIntegralCoset F q_w ∧ IsIntegralCoset F q_y := by
      rw [show ι₀[F, n] ((z • q_y).out, 1) = ι₀[F, n] (z * q_y.out, 1) *
            ι₀[F, n] ((z * q_y.out)⁻¹ * (z • q_y).out, 1) by
            rw [← map_mul]; exact congrArg _ (Prod.ext (by simp [mul_assoc]) (by simp)),
        rowInt_mul_K F _ _ (glDoublingEmbed_mem_K F hk_zy)]; exact rowInt_doubling_iff F q_w q_y
    have hdet_zy : cosetDetVal F (z • q_y) = 0 + (-cosetDetVal F q_w) + cosetDetVal F q_y := by
      rw [cosetDetVal_smul, detVal_out F (τQ[F, n] q_w), cosetDetVal_rev, zero_add]
    dsimp only [term, detWt, eZG, Equiv.coe_fn_mk]; rw [hrow]; dsimp only [z] at hPhi hdet_zy
    by_cases hw : IsIntegralCoset F q_w <;> by_cases hy : IsIntegralCoset F q_y
    · set dw := cosetDetVal F q_w; set dy := cosetDetVal F q_y
      simp only [hw, hy, and_self, ↓reduceIte, hPhi, hdet_zy, cosetDetVal_rev]
      rw [mul_assoc, detWt_mul_godWt F χ₁ χ₂ s 0 dy (-dw), zpow_zero, one_mul, _root_.zpow_neg,
        inv_inv, zero_sub, neg_neg]; ring
    all_goals simp [hw, hy]
  have houter_abs := hasSum_coeff F (fun i ↦ (absSatake α i.rev)⁻¹) (χ₂ : ℂ) s 1 fun i ↦ by
    simpa [absSatake, norm_mul, norm_inv] using hconv₂ i.rev
  have hinner (q_w : Q) := hasSum_coeff F α (χ₁ : ℂ) s (τQ[F, n] q_w).out hconv₁
  have hnorm_eZG : Summable (fun p : Q × Q ↦ ‖term (eZG p)‖) := by
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun q_w ↦ by simp_rw [hterm_eZG, norm_mul]; exact (hinner q_w).1.mul_left _, ?_⟩
    let C₁ : ℝ := ∑' q : Q, if IsIntegralCoset F q then ‖φ[F, α] q.out * detWt F χ₁ s q‖ else 0
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun q_w ↦ ?_)
      (houter_abs.1.mul_right C₁)
    simp_rw [hterm_eZG, norm_mul, tsum_mul_left]; by_cases hw : IsIntegralCoset F q_w
    · simp only [hw, ↓reduceIte, one_mul]; have hnn := (norm_coeff_le F α (τQ[F, n] q_w).out).2
      have hnorm_Phi : (Φ[F, absSatake α] (τQ[F, n] q_w).out).re =
          ‖Φ[F, fun i ↦ (absSatake α i.rev)⁻¹] q_w.out‖ := by
        rw [← coeff_rev_out F (absSatake α) q_w, Complex.norm_eq_sqrt_sq_add_sq, hnn.2,
          zero_pow two_ne_zero, add_zero, Real.sqrt_sq hnn.1]
      exact (mul_le_mul_of_nonneg_left (hinner q_w).2.2 (norm_nonneg _)).trans_eq (by
        change _ * (_ * C₁) = _; simp only [hnorm_Phi, norm_mul]; ring)
    · simp [hw]
  have hnorm_term : Summable (fun p : Q × Q ↦ ‖term p‖) := eZG.summable_iff.mp hnorm_eZG
  have hnorm_swap : Summable (fun p : Q × Q ↦ ‖term (p.2, p.1)‖) :=
    (Equiv.prodComm Q Q).summable_iff.mpr hnorm_term
  have hgod_eq (q_g : Q) : (∑' q_z : Q, term (q_z, q_g)) =
      splitDoublingGLNormFactor (qF[F]) n χ₁ χ₂ s * (Φ[F, α] q_g.out *
        splitDoublingGLSphericalSection F χ₁ χ₂ s (ι₀[F, n] (q_g.out, 1))) := by
    rw [← mul_left_comm, ← godementSiegelSection_eq_normFactor_mul_spherical F χ₁ χ₂ s hconv_d]
    unfold godementSiegelSection
    rw [show toAdd (normalizedValuation F (ι₀[F, n] (q_g.out, 1)).det) = cosetDetVal F q_g from
      (Units.ext (by rw [glDoublingEmbed_det, map_one, Units.val_one, mul_one]) :
        (ι₀[F, n] (q_g.out, 1)).det = q_g.out.det).symm ▸ detVal_out F q_g,
      ← mul_assoc, ← tsum_mul_left]
    exact tsum_congr fun q_z ↦ by dsimp only [term, detWt, godWt]; split_ifs <;> ring
  have hzeta_abs : Summable (fun q_g : Q ↦ ‖Φ[F, α] q_g.out *
      splitDoublingGLSphericalSection F χ₁ χ₂ s (ι₀[F, n] (q_g.out, 1))‖) := by
    have hswap' := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hnorm_swap
    have hbd (q_g : Q) : ‖splitDoublingGLNormFactor (qF[F]) n χ₁ χ₂ s‖ *
        ‖Φ[F, α] q_g.out * splitDoublingGLSphericalSection F χ₁ χ₂ s (ι₀[F, n] (q_g.out, 1))‖ ≤
        ∑' q_z : Q, ‖term (q_z, q_g)‖ := by
      rw [← norm_mul, ← hgod_eq q_g]; exact norm_tsum_le_tsum_norm (hswap'.1 q_g)
    simpa [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hd_ne)] using
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbd hswap'.2).mul_left
        ‖splitDoublingGLNormFactor (qF[F]) n χ₁ χ₂ s‖⁻¹
  refine ⟨hzeta_abs, eq_div_of_mul_eq hd_ne ?_⟩
  rw [mul_comm]; unfold unramifiedDoublingGLZeta; rw [← tsum_mul_left]; simp_rw [← hgod_eq]
  have hswap : (∑' q_g : Q, ∑' q_z : Q, term (q_z, q_g)) = ∑' p : Q × Q, term (eZG p) :=
    ((Summable.of_norm hnorm_swap).tsum_prod' fun q_g ↦ Summable.of_norm
      (((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hnorm_swap).1 q_g)).symm.trans
      (((Equiv.prodComm Q Q).tsum_eq term).trans (eZG.tsum_eq term).symm)
  rw [hswap, (Summable.of_norm hnorm_eZG).tsum_prod' fun q_w ↦ Summable.of_norm
    (((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hnorm_eZG).1 q_w)]
  simp_rw [hterm_eZG, tsum_mul_left]
  rw [tsum_congr fun q_w ↦ (show (if IsIntegralCoset F q_w then detWt F χ₂ s q_w else 0) *
        (∑' q_y : Q, if IsIntegralCoset F q_y then
          Φ[F, α] ((τQ[F, n] q_w).out * q_y.out) * detWt F χ₁ s q_y else 0) =
        (if IsIntegralCoset F q_w then Φ[F, fun i ↦ (α i.rev)⁻¹] (1 * q_w.out) *
          detWt F χ₂ s q_w else 0) * splitDoublingGLStandardLFactor (qF[F]) (fun i ↦ (α i : ℂ))
          χ₁ (s + 1 / 2) by
      rw [(hinner q_w).2.1.tsum_eq]; by_cases hw : IsIntegralCoset F q_w
      · simp only [hw, ↓reduceIte, one_mul, coeff_rev_out]; ring
      · simp [hw]), tsum_mul_right,
    (hasSum_coeff F (fun i ↦ (α i.rev)⁻¹) (χ₂ : ℂ) s 1
      fun i ↦ by simpa using hconv₂ i.rev).2.1.tsum_eq,
    glSphericalMatrixCoeff_one, one_mul, mul_comm]
  unfold splitDoublingGLCombinedLFactor splitDoublingGLStandardLFactor; congr 1
  rw [← Equiv.prod_comp Fin.revPerm]; exact prod_congr rfl fun i _ ↦ by simp [Fin.revPerm]

/-- Tempered Siegel--Weil specialization at `s = (M - n)/2` (`M > 2n`, `χ₁ = χ₂ = 1`, `‖α_i‖=1`). -/
theorem unramifiedDoublingGL_siegelWeil_tempered {n M : ℕ} (hM : 2 * n < M)
    (α : Fin n → ℂˣ) (htemp : ∀ i : Fin n, ‖(α i : ℂ)‖ = 1) :
    unramifiedDoublingGLZeta F α 1 1 (((M : ℂ) - (n : ℂ)) / 2) =
      splitDoublingGLCombinedLFactor (qF[F]) α 1 1 (((M : ℂ) - (n : ℂ) + 1) / 2) /
        splitDoublingGLNormFactor (qF[F]) n 1 1 (((M : ℂ) - (n : ℂ)) / 2) := by
  have hq : (1 : ℝ) < (qF[F] : ℝ) := by exact_mod_cast Finite.one_lt_card (α := 𝓀[F])
  have hM' : (2 * n : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hrpow : (qF[F] : ℝ) ^ (-((((M : ℂ) - (n : ℂ)) / 2).re + 1 / 2)) < 1 := by
    rw [show (((M : ℂ) - (n : ℂ)) / 2).re + 1 / 2 = ((M : ℝ) - (n : ℝ) + 1) / 2 by simp; ring]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [← show ((M : ℂ) - (n : ℂ)) / 2 + 1 / 2 = ((M : ℂ) - (n : ℂ) + 1) / 2 by ring]
  exact (unramifiedDoublingGL_eq_Lfactor_ratio F α 1 1 (((M : ℂ) - (n : ℂ)) / 2)
    (fun i ↦ by simpa [htemp i] using hrpow) (fun i ↦ by simpa [htemp i] using hrpow)).2
end ZonalSphericalAndDoublingZeta
section GroundWitnessesAndSharpness
local notation "K2[" n "]" => integralSubgroup (Fin n) (𝒪[ℚ_[2]] : Subring ℚ_[2])
private lemma two_cpow_neg (z : ℂ) (k : ℕ) (h : z = -(k : ℂ)) : (2 : ℂ) ^ z = ((2 : ℂ) ^ k)⁻¹ := by
  rw [h, Complex.cpow_neg, Complex.cpow_natCast]

private lemma eval_Q2_rank1 (s : ℂ) :
    splitDoublingGLCombinedLFactor (qF[ℚ_[2]]) ![1] 1 1 s =
      (1 - (2 : ℂ) ^ (-s))⁻¹ * (1 - (2 : ℂ) ^ (-s))⁻¹ ∧
    splitDoublingGLNormFactor (qF[ℚ_[2]]) 1 1 1 s = (1 - (2 : ℂ) ^ (-(2 * s + 1)))⁻¹ := by
  rw [Padic.natCard_residueField]
  simp [splitDoublingGLCombinedLFactor, splitDoublingGLStandardLFactor, splitDoublingGLNormFactor]

/-- Rank-$1$ `0`-binder witness over $\mathbb{Q}_2$: $Z_2(1/2, \Phi_{(1)}, f_{1/2}^\circ) = 3$. -/
theorem unramifiedDoublingGL_ground_Q2_rank1 :
    unramifiedDoublingGLZeta ℚ_[2] ![1] 1 1 (1 / 2) = 3 := by
  rw [(unramifiedDoublingGL_eq_Lfactor_ratio ℚ_[2] ![1] 1 1 (1 / 2)
      (fun i ↦ by fin_cases i; simp [Padic.natCard_residueField]; norm_num)
      (fun i ↦ by fin_cases i; simp [Padic.natCard_residueField]; norm_num)).2]
  change splitDoublingGLCombinedLFactor (qF[ℚ_[2]]) ![1] 1 1 (1 / 2 + 1 / 2) /
    splitDoublingGLNormFactor (qF[ℚ_[2]]) 1 1 1 (1 / 2) = 3
  rw [(eval_Q2_rank1 (1 / 2 + 1 / 2)).1, (eval_Q2_rank1 (1 / 2)).2,
    two_cpow_neg _ 1 (by norm_num), two_cpow_neg _ 2 (by norm_num)]; norm_num

/-- Rank-$2$ 0-binder witness over $\mathbb{Q}_2$: $Z_2(1/2, \Phi_{(1,-1)}, f_{1/2}^\circ)=5/2$. -/
theorem unramifiedDoublingGL_ground_Q2_rank2 :
    unramifiedDoublingGLZeta ℚ_[2] ![1, -1] 1 (-1) (1 / 2) = 5 / 2 := by
  rw [(unramifiedDoublingGL_eq_Lfactor_ratio ℚ_[2] ![1, -1] 1 (-1) (1 / 2)
      (fun i ↦ by fin_cases i <;> simp [Padic.natCard_residueField] <;> norm_num)
      (fun i ↦ by fin_cases i <;> simp [Padic.natCard_residueField] <;> norm_num)).2,
    Padic.natCard_residueField]
  simp only [splitDoublingGLCombinedLFactor, splitDoublingGLStandardLFactor,
    splitDoublingGLNormFactor, Fin.prod_univ_two, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Units.val_one, Units.val_neg, inv_one, inv_neg,
    one_mul, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [two_cpow_neg _ 1 (by norm_num), two_cpow_neg _ 2 (by norm_num),
    two_cpow_neg _ 3 (by norm_num)]; norm_num

/-- Drop-one sharpness (convergence abscissa): at $s = -1/2$ over $\mathbb{Q}_2$ ($n = 1$), the
doubling zeta series diverges because every term equals $1$. -/
theorem sharpness_drop_convergence_abscissa :
    ¬ Summable (fun q : GL (Fin 1) ℚ_[2] ⧸ K2[1] ↦ glSphericalMatrixCoeff ℚ_[2] ![1] q.out *
      splitDoublingGLSphericalSection ℚ_[2] 1 1 (-1 / 2) (glDoublingEmbed ℚ_[2] 1 (q.out, 1))) := by
  let ϖ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hϖ_eq := (isUniformizer_def ϖ).mp (Padic.isUniformizer_natCast_self (p := 2))
  let q (k : ℕ) : GL (Fin 1) ℚ_[2] ⧸ K2[1] := QuotientGroup.mk (diagGL (fun _ : Fin 1 ↦ ϖ ^ k))
  have hq_inj : Function.Injective q := fun k₁ k₂ h ↦ by
    have hd (k : ℕ) : cosetDetVal ℚ_[2] (q k) = (k : ℤ) := by
      change toAdd (normalizedValuation ℚ_[2] (diagGL (fun _ : Fin 1 ↦ ϖ ^ k)).det) = k
      rw [show (diagGL (fun _ : Fin 1 ↦ ϖ ^ k)).det = ϖ ^ k from
        Units.ext (by change (diagGL _).val.det = _; rw [diagGL_coe]; simp), map_pow, hϖ_eq]; simp
    have := congrArg (cosetDetVal ℚ_[2]) h; rw [hd, hd] at this; exact_mod_cast this
  have hPhi1 (x : GL (Fin 1) ℚ_[2]) : glSphericalMatrixCoeff ℚ_[2] ![1] x = 1 := by
    have hfin := fin_quot_K ℚ_[2] _ (isOpen_conjStab ℚ_[2] 1 x); unfold glSphericalMatrixCoeff
    simp_rw [show ∀ y, φ[ℚ_[2], ![1]] y = 1 from fun y ↦ by
      unfold glIwasawaSphericalVec
      rw [glBorelModulusSqrt_apply, Units.val_zpow_eq_zpow_val, borelModulus_exp_eq]; simp]
    rw [(hasSum_const_of_finite hfin (1 : ℂ)).tsum_eq, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (@Finite.card_pos _ hfin ⟨QuotientGroup.mk 1⟩).ne')]
  intro hsum
  have h1 : Summable (fun _ : ℕ ↦ (1 : ℂ)) := (hsum.comp_injective hq_inj).congr fun k ↦ by
    dsimp; rw [hPhi1, one_mul]; unfold splitDoublingGLSphericalSection
    rw [show (-1 / 2 + ((1 : ℕ) : ℂ) / 2 : ℂ) = 0 by norm_num]; simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1.tendsto_atTop_zero)

/-- Drop-one sharpness counterexample (denominator and $+1/2$ shift) over $\mathbb{Q}_2$. -/
theorem sharpness_drop_normFactor_and_half_shift :
    unramifiedDoublingGLZeta ℚ_[2] ![1] 1 1 (1 / 2) ≠
      splitDoublingGLCombinedLFactor (qF[ℚ_[2]]) ![1] 1 1 (1 / 2 + 1 / 2) ∧
    unramifiedDoublingGLZeta ℚ_[2] ![1] 1 1 (1 / 2) ≠
      splitDoublingGLCombinedLFactor (qF[ℚ_[2]]) ![1] 1 1 (1 / 2) /
        splitDoublingGLNormFactor (qF[ℚ_[2]]) 1 1 1 (1 / 2) := by
  rw [unramifiedDoublingGL_ground_Q2_rank1, (eval_Q2_rank1 (1 / 2 + 1 / 2)).1,
    (eval_Q2_rank1 (1 / 2)).1, (eval_Q2_rank1 (1 / 2)).2,
    two_cpow_neg (-(1 / 2 + 1 / 2)) 1 (by norm_num),
    two_cpow_neg (-(2 * (1 / 2) + 1)) 2 (by norm_num)]
  refine ⟨by norm_num, fun heq ↦ ?_⟩; set x : ℂ := (2 : ℂ) ^ (-(1 / 2 : ℂ))
  have hx2 : x ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
      two_cpow_neg _ 1 (by norm_num)]; norm_num
  have hx_ne : 1 - x ≠ 0 := fun h ↦ by
    have hx1 : x = 1 := by linear_combination -h
    rw [hx1] at hx2; norm_num at hx2
  have h4 : (4 : ℂ) * (1 - x) ^ 2 = 1 := by
    have h' : (1 - x)⁻¹ * (1 - x)⁻¹ = (4 : ℂ) := by
      linear_combination -(4 / 3 : ℂ) *
        (by simpa [x, show (1 - ((2 : ℂ) ^ 2)⁻¹)⁻¹ = (4 / 3 : ℂ) by norm_num] using heq :
          (3 : ℂ) = (1 - x)⁻¹ * (1 - x)⁻¹ / (4 / 3 : ℂ))
    field_simp [hx_ne] at h'; linear_combination -h'
  have h64 : (64 : ℂ) * (1 / 2 : ℂ) = 25 := by
    linear_combination (8 * x + 5) * (by linear_combination -h4 + 4 * hx2 : (8 : ℂ) * x = 5)
      - 64 * hx2
  norm_num at h64
end GroundWitnessesAndSharpness
end PaperLib.SiegelWeil
end
