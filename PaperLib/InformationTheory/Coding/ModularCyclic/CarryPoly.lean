module

public import PaperLib.InformationTheory.Coding.ModularCyclic.GrayMap
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.FieldTheory.Finite.Basic

/-!
# Lagrange Carry Polynomial, Linearity Criterion, and Multilinear Carry Extraction

Bivariate Lagrange carry polynomial $P_p(X, Y) \in (\mathbb{Z} / p \mathbb{Z})[X, Y]$ governing
the additive defect of the Ling–Solé Gray map over $\mathbb{Z} / p^2 \mathbb{Z}$:

1. Carry polynomial `ModularCyclic.carryPoly`, carry evaluation `ModularCyclic.evalCarryPoly` via
   Wilson's theorem, cocycle identity `ModularCyclic.zmodSqGray_add`, $\mathbb{F}_p$-linearity
   criterion `ModularCyclic.exists_submodule_wordGrayMap_image_iff`, and effective degree-support
   bounds comparing `ModularCyclic.carryDegSupport` ($L^*(p)$) with
   `ModularCyclic.carryDegBoundSet` ($L(p)$).
2. Multilinear carry extraction `ModularCyclic.forall_evalCarryPoly_mem_iff_forall_prod_mem` via
   multiplicative character orthogonality and finite-difference polarization.
3. Irregular-prime strictness `ModularCyclic.five_notMem_carryDegSupport_37` and subspace
   counterexample `ModularCyclic.exists_subspace_counterexample_carryDegBoundSet_37` at $p = 37$.

## Main declarations

* `ModularCyclic.carryPoly`, `ModularCyclic.evalCarryPoly`, `ModularCyclic.carryDegSupport`,
  `ModularCyclic.carryDegBoundSet`, `ModularCyclic.evalCarryPoly_eq_ite`,
  `ModularCyclic.zmodSqGray_add`, `ModularCyclic.exists_submodule_wordGrayMap_image_iff`,
  `ModularCyclic.bounds_of_mem_support_carryPoly`, `ModularCyclic.coeff_carryPoly_of_bounds`,
  `ModularCyclic.carryDegSupport_two`, `ModularCyclic.pair_subset_carryDegSupport`,
  `ModularCyclic.carryDegSupport_subset_carryDegBoundSet`, `ModularCyclic.carryDegSupport_three`,
  `ModularCyclic.carryDegSupport_five`.
* `ModularCyclic.forall_evalCarryPoly_mem_iff_forall_prod_mem`.
* `ModularCyclic.five_mem_carryDegBoundSet_37`, `ModularCyclic.five_notMem_carryDegSupport_37`,
  `ModularCyclic.carryDegSupport_ssubset_carryDegBoundSet_37`,
  `ModularCyclic.exists_subspace_counterexample_carryDegBoundSet_37`.
-/

@[expose] public section

open Finset

namespace ModularCyclic

/-! ### 2. Lagrange carry polynomial, cocycle identity, and degree support -/

section CarryPoly

/-- Bivariate Lagrange carry polynomial
$P_p(X_0, X_1) \in (\mathbb{Z} / p \mathbb{Z})[X_0, X_1]$. -/
noncomputable def carryPoly (p : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc (p - a) (p - 1),
    (∏ m ∈ (Finset.range p).erase a, (MvPolynomial.X 0 - MvPolynomial.C (m : ZMod p))) *
    (∏ m ∈ (Finset.range p).erase b, (MvPolynomial.X 1 - MvPolynomial.C (m : ZMod p)))

/-- Definitional formula for `ModularCyclic.carryPoly`. -/
theorem carryPoly_def (p : ℕ) :
    carryPoly p = ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc (p - a) (p - 1),
      (∏ m ∈ (Finset.range p).erase a, (MvPolynomial.X 0 - MvPolynomial.C (m : ZMod p))) *
      (∏ m ∈ (Finset.range p).erase b, (MvPolynomial.X 1 - MvPolynomial.C (m : ZMod p))) := rfl

/-- Evaluation $(x, y) \mapsto P_p(x, y)$ of `carryPoly p` on `ZMod p × ZMod p`. -/
noncomputable def evalCarryPoly (p : ℕ) (x y : ZMod p) : ZMod p :=
  MvPolynomial.eval ![x, y] (carryPoly p)

/-- Definitional formula for `ModularCyclic.evalCarryPoly`. -/
theorem evalCarryPoly_def (p : ℕ) (x y : ZMod p) :
    evalCarryPoly p x y = MvPolynomial.eval ![x, y] (carryPoly p) := rfl

/-- Effective homogeneous-degree support $L^*(p)$ of `carryPoly p`. -/
noncomputable def carryDegSupport (p : ℕ) : Finset ℕ :=
  (carryPoly p).support.image (fun d ↦ d 0 + d 1)

/-- Definitional formula for `ModularCyclic.carryDegSupport`. -/
theorem carryDegSupport_def (p : ℕ) :
    carryDegSupport p = (carryPoly p).support.image (fun d ↦ d 0 + d 1) := rfl

@[simp, grind =] theorem mem_carryDegSupport_iff {p ℓ : ℕ} :
    ℓ ∈ carryDegSupport p ↔ ∃ d ∈ (carryPoly p).support, d 0 + d 1 = ℓ := Finset.mem_image

/-- Candidate total-degree bound set
$L(p) = \{1 + 2 i : 1 \le i \le (p - 1) / 2\} \cup \{p - 1\}$. -/
def carryDegBoundSet (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((p - 1) / 2)).image (fun i ↦ 1 + 2 * i) ∪ {p - 1}

/-- Definitional formula for `ModularCyclic.carryDegBoundSet`. -/
theorem carryDegBoundSet_def (p : ℕ) :
    carryDegBoundSet p = (Finset.Icc 1 ((p - 1) / 2)).image (fun i ↦ 1 + 2 * i) ∪ {p - 1} := rfl

@[simp, grind =] theorem mem_carryDegBoundSet_iff {p ℓ : ℕ} :
    ℓ ∈ carryDegBoundSet p ↔
      (∃ i, (1 ≤ i ∧ i ≤ (p - 1) / 2) ∧ 1 + 2 * i = ℓ) ∨ ℓ = p - 1 := by
  simp [carryDegBoundSet_def, or_comm]

private lemma natCast_ne_zero_of_pos_lt {p a : ℕ} (ha0 : 0 < a) (ha : a < p) :
    (a : ZMod p) ≠ 0 := fun h0 ↦ by
  have hv := congrArg ZMod.val h0; rw [ZMod.val_natCast_of_lt ha, ZMod.val_zero] at hv; omega

private lemma sum_Icc_one_succ {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.Icc 1 (m + 1), f j) = (∑ j ∈ Finset.Icc 1 m, f j) + f (m + 1) := by
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

private lemma sum_Icc_sub_rev (p : ℕ) {c d : ℕ} {α : Type*} [AddCommMonoid α]
    (hcd : c ≤ d) (hdp : d < p) (f : ℕ → α) :
    (∑ b ∈ Finset.Icc c d, f b) = ∑ j ∈ Finset.Icc (p - d) (p - c), f (p - j) := by
  refine Finset.sum_bij (fun b _ ↦ p - b)
    (fun b hb ↦ by rw [Finset.mem_Icc] at hb ⊢; omega)
    (fun b₁ hb₁ b₂ hb₂ _ ↦ by rw [Finset.mem_Icc] at hb₁ hb₂; omega)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; exact ⟨p - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun b hb ↦ congrArg f (by rw [Finset.mem_Icc] at hb; omega)

private lemma prod_erase_sub_natCast_eq_ite {p a : ℕ} [Fact p.Prime] (ha : a < p) (x : ZMod p) :
    (∏ m ∈ (Finset.range p).erase a, (x - (m : ZMod p))) = if x.val = a then -1 else 0 := by
  by_cases hxa : x.val = a
  · simp only [hxa, ↓reduceIte]
    rw [show x = (a : ZMod p) by rw [← hxa, ZMod.natCast_zmod_val]]
    have hbij : (∏ m ∈ (Finset.range p).erase a, ((a : ZMod p) - (m : ZMod p))) =
        ∏ u : (ZMod p)ˣ, (u : ZMod p) := by
      refine Finset.prod_bij (fun m hm ↦ Units.mk0 ((a : ZMod p) - (m : ZMod p)) ?_)
        (fun _ _ ↦ Finset.mem_univ _) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun u _ ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_erase, Finset.mem_range] at hm; rw [sub_ne_zero]; intro heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hm.2] at hv; exact hm.1 hv.symm
      · rw [Finset.mem_erase, Finset.mem_range] at hm₁ hm₂
        have hv : (a : ZMod p) - (m₁ : ZMod p) = (a : ZMod p) - (m₂ : ZMod p) := by
          simpa using congrArg Units.val h
        have hval := congrArg ZMod.val (show (m₁ : ZMod p) = m₂ by linear_combination -hv)
        rwa [ZMod.val_natCast_of_lt hm₁.2, ZMod.val_natCast_of_lt hm₂.2] at hval
      · let z : ZMod p := (a : ZMod p) - (u : ZMod p)
        refine ⟨z.val, Finset.mem_erase.mpr ⟨fun hz ↦ u.ne_zero ?_,
          Finset.mem_range.mpr (ZMod.val_lt z)⟩, ?_⟩
        · have hzu : z = (a : ZMod p) := by rw [← hz, ZMod.natCast_zmod_val]
          dsimp [z] at hzu; linear_combination -hzu
        · ext; dsimp [z]; rw [ZMod.natCast_zmod_val]; ring
    rw [hbij]
    simp_rw [← Units.coeHom_apply, ← map_prod (Units.coeHom (ZMod p)),
      FiniteField.prod_univ_units_id_eq_neg_one, Units.coeHom_apply, Units.val_neg, Units.val_one]
  · simp only [hxa, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hxa, Finset.mem_range.mpr (ZMod.val_lt x)⟩)
      (by rw [ZMod.natCast_zmod_val, sub_self])

/-- For prime `p`, `evalCarryPoly p x y` equals `1` when `p ≤ x.val + y.val` and `0` otherwise. -/
theorem evalCarryPoly_eq_ite (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    evalCarryPoly p x y = if p ≤ x.val + y.val then 1 else 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hx_lt : x.val < p := ZMod.val_lt x
  have hy_lt : y.val < p := ZMod.val_lt y
  rw [evalCarryPoly_def, carryPoly_def]
  simp only [map_sum, map_mul, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum : (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc (p - a) (p - 1),
      (∏ m ∈ (Finset.range p).erase a, (x - (m : ZMod p))) *
      (∏ m ∈ (Finset.range p).erase b, (y - (m : ZMod p)))) =
      ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc (p - a) (p - 1),
        (if x.val = a then (-1 : ZMod p) else 0) * (if y.val = b then (-1 : ZMod p) else 0) :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
      rw [Finset.mem_Icc] at ha hb
      rw [prod_erase_sub_natCast_eq_ite (by omega) x, prod_erase_sub_natCast_eq_ite (by omega) y]
  rw [hsum]
  by_cases hcarry : p ≤ x.val + y.val
  · simp only [hcarry, ↓reduceIte]
    rw [Finset.sum_eq_single x.val]
    · rw [Finset.sum_eq_single y.val]
      · simp
      · intro b _ hby; simp [Ne.symm hby]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
    · intro a _ hax; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hax]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  · simp only [hcarry, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_Icc] at ha hb
    by_cases hxa : x.val = a
    · simp [show y.val ≠ b by omega]
    · simp [hxa]

/-- Cocycle identity for `zmodSqGray` expressing the failure of $\mathbb{F}_p$-additivity via
`evalCarryPoly p`. -/
theorem zmodSqGray_add (p : ℕ) [Fact p.Prime] (θ η : ZMod (p ^ 2)) :
    zmodSqGray p (θ + η) = zmodSqGray p θ + zmodSqGray p η +
      zmodSqGray p (zmodSqLiftP p (evalCarryPoly p (zmodSqModP p θ) (zmodSqModP p η))) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set θ₀ := θ.val / p; set θ₁ := θ.val % p; set η₀ := η.val / p; set η₁ := η.val % p
  have hθ₁_lt : θ₁ < p := Nat.mod_lt _ hp_pos
  have hη₁_lt : η₁ < p := Nat.mod_lt _ hp_pos
  set c : ℕ := if p ≤ θ₁ + η₁ then 1 else 0
  set r₁ : ℕ := if p ≤ θ₁ + η₁ then θ₁ + η₁ - p else θ₁ + η₁
  have hr₁_lt : r₁ < p := by dsimp [r₁]; split_ifs <;> omega
  have hcarry_nat : θ₁ + η₁ = p * c + r₁ := by dsimp [c, r₁]; split_ifs <;> omega
  have hsum_val : θ.val + η.val = p * (θ₀ + η₀ + c) + r₁ := by
    have hθ := Nat.div_add_mod θ.val p; have hη := Nat.div_add_mod η.val p
    dsimp [θ₀, θ₁, η₀, η₁] at *; linarith
  set q := (θ₀ + η₀ + c) % p; set k := (θ₀ + η₀ + c) / p
  have hq_lt : q < p := Nat.mod_lt _ hp_pos
  have hlt_sq : p * q + r₁ < p ^ 2 := by
    calc p * q + r₁ ≤ p * (p - 1) + (p - 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left p (by omega)) (by omega)
      _ < p ^ 2 := by
        cases p with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; nlinarith
  have hadd_val : (θ + η).val = p * q + r₁ := by
    have hdecomp : θ.val + η.val = (p * q + r₁) + p ^ 2 * k := by
      have hk := Nat.div_add_mod (θ₀ + η₀ + c) p; dsimp [q, k] at *; nlinarith
    rw [ZMod.val_add, hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_sq]
  have hquot_add : zmodSqQuotP p (θ + η) = zmodSqQuotP p θ + zmodSqQuotP p η +
      evalCarryPoly p (zmodSqModP p θ) (zmodSqModP p η) := by
    rw [zmodSqQuotP_def, hadd_val, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hr₁_lt, add_zero,
      evalCarryPoly_eq_ite, val_zmodSqModP, val_zmodSqModP]
    have hq_cast : (q : ZMod p) = (θ₀ : ZMod p) + (η₀ : ZMod p) + (c : ZMod p) := by
      dsimp [q]; rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add]
    have hc_cast : (if p ≤ θ₁ + η₁ then (1 : ZMod p) else 0) = (c : ZMod p) := by
      dsimp [c]; split_ifs <;> simp
    dsimp [θ₁, η₁] at hc_cast; rw [hq_cast, hc_cast, zmodSqQuotP_def, zmodSqQuotP_def]
  ext j
  simp only [Pi.add_apply, zmodSqGray_apply, zmodSqGray_zmodSqLiftP, hquot_add, zmodSqModP_add]
  ring

/-- Coordinatewise Gray cocycle identity for words over `ZMod (p ^ 2)`. -/
theorem wordGrayMap_add (p : ℕ) [Fact p.Prime] (ι : Type*) (u v : ι → ZMod (p ^ 2)) :
    wordGrayMap p ι (u + v) = wordGrayMap p ι u + wordGrayMap p ι v +
      wordGrayMap p ι (fun i ↦ zmodSqLiftP p
        (evalCarryPoly p (zmodSqModP p (u i)) (zmodSqModP p (v i)))) := by
  ext ⟨i, j⟩; simpa [wordGrayMap_apply] using congrFun (zmodSqGray_add p (u i) (v i)) j

/-- For a $\mathbb{Z} / p^2 \mathbb{Z}$-submodule $C \subseteq (\mathbb{Z} / p^2 \mathbb{Z})^\iota$,
its Gray image `wordGrayMap p ι '' C` is an $\mathbb{F}_p$-linear subspace if and only if `C` is
closed under coordinatewise lifted carry `zmodSqLiftP p (evalCarryPoly p ...)`. -/
theorem exists_submodule_wordGrayMap_image_iff (p : ℕ) [Fact p.Prime] {ι : Type*}
    (C : Submodule (ZMod (p ^ 2)) (ι → ZMod (p ^ 2))) :
    (∃ L : Submodule (ZMod p) (ι × Fin p → ZMod p),
      (L : Set (ι × Fin p → ZMod p)) = wordGrayMap p ι '' (C : Set (ι → ZMod (p ^ 2)))) ↔
      ∀ u ∈ C, ∀ v ∈ C,
        (fun i ↦ zmodSqLiftP p
          (evalCarryPoly p (zmodSqModP p (u i)) (zmodSqModP p (v i)))) ∈ C := by
  constructor
  · rintro ⟨L, hL⟩ u hu v hv
    set w : ι → ZMod (p ^ 2) := fun i ↦
      zmodSqLiftP p (evalCarryPoly p (zmodSqModP p (u i)) (zmodSqModP p (v i)))
    have hmem_w : wordGrayMap p ι w ∈ L := by
      rw [show wordGrayMap p ι w =
          wordGrayMap p ι (u + v) - (wordGrayMap p ι u + wordGrayMap p ι v) by
        rw [wordGrayMap_add]; abel]
      refine L.sub_mem ?_ (L.add_mem ?_ ?_) <;> rw [← SetLike.mem_coe, hL]
      · exact ⟨u + v, C.add_mem hu hv, rfl⟩
      · exact ⟨u, hu, rfl⟩
      · exact ⟨v, hv, rfl⟩
    rw [← SetLike.mem_coe, hL] at hmem_w
    rcases hmem_w with ⟨u', hu', hu'w⟩; rwa [← wordGrayMap_injective p ι hu'w]
  · intro hclosed
    have hzero : (0 : ι × Fin p → ZMod p) ∈ wordGrayMap p ι '' (C : Set (ι → ZMod (p ^ 2))) :=
      ⟨0, C.zero_mem, wordGrayMap_zero p ι⟩
    have hadd : ∀ {x y : ι × Fin p → ZMod p},
        x ∈ wordGrayMap p ι '' (C : Set (ι → ZMod (p ^ 2))) →
        y ∈ wordGrayMap p ι '' (C : Set (ι → ZMod (p ^ 2))) →
        x + y ∈ wordGrayMap p ι '' (C : Set (ι → ZMod (p ^ 2))) := by
      rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      set c : ι → ZMod p := fun i ↦ evalCarryPoly p (zmodSqModP p (u i)) (zmodSqModP p (v i))
      set w : ι → ZMod (p ^ 2) := fun i ↦ zmodSqLiftP p (c i)
      refine ⟨u + v - w, C.sub_mem (C.add_mem hu hv) (hclosed u hu v hv), ?_⟩
      rw [sub_eq_add_neg, wordGrayMap_add]
      have hcarry_zero : (fun i ↦ zmodSqLiftP p
          (evalCarryPoly p (zmodSqModP p ((u + v) i)) (zmodSqModP p ((-w) i)))) = 0 := by
        ext i; rw [show zmodSqModP p ((-w) i) = 0 by simp [w], evalCarryPoly_eq_ite]
        have hlt : ¬ p ≤ (zmodSqModP p ((u + v) i)).val + 0 :=
          not_le.mpr (by simpa using ZMod.val_lt (zmodSqModP p ((u + v) i)))
        simp only [ZMod.val_zero, hlt, ↓reduceIte, zmodSqLiftP_zero, Pi.zero_apply]
      have hneg_w : wordGrayMap p ι (-w) = -wordGrayMap p ι w := by
        ext ⟨i, j⟩
        simp only [wordGrayMap_apply, Pi.neg_apply, w, ← zmodSqLiftP_neg, zmodSqGray_zmodSqLiftP]
      rw [hcarry_zero, wordGrayMap_zero, add_zero, hneg_w, wordGrayMap_add]; abel
    have hnsmul : ∀ (n : ℕ) {x : ι × Fin p → ZMod p},
        x ∈ wordGrayMap p ι '' (C : Set (ι → ZMod (p ^ 2))) →
        n • x ∈ wordGrayMap p ι '' (C : Set (ι → ZMod (p ^ 2))) := fun n _ hx ↦ by
      induction n with | zero => simpa using hzero | succ n ih => rw [succ_nsmul]; exact hadd ih hx
    refine ⟨{
      carrier := wordGrayMap p ι '' (C : Set (ι → ZMod (p ^ 2)))
      zero_mem' := hzero
      add_mem' := hadd
      smul_mem' := fun a x hx ↦
        (show a • x = a.val • x by
          ext ij; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
            ZMod.natCast_zmod_val]) ▸ hnsmul a.val hx }, rfl⟩

/-! ### 2B. Monomial expansion and effective degree-support bounds -/

private lemma univ_poly_lagrange_eq_sum {p a : ℕ} [Fact p.Prime] (ha1 : 1 ≤ a) (ha2 : a ≤ p - 1) :
    (∏ m ∈ (Finset.range p).erase a, (Polynomial.X - Polynomial.C (m : ZMod p))) =
      ∑ r ∈ Finset.Icc 1 (p - 1),
        Polynomial.C ((a : ZMod p) ^ (p - 1 - r)) * Polynomial.X ^ r := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have ha_lt : a < p := by omega
  have ha_ne : (a : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt ha1 ha_lt
  set L : Polynomial (ZMod p) :=
    ∏ m ∈ (Finset.range p).erase a, (Polynomial.X - Polynomial.C (m : ZMod p))
  set R : Polynomial (ZMod p) :=
    ∑ r ∈ Finset.Icc 1 (p - 1), Polynomial.C ((a : ZMod p) ^ (p - 1 - r)) * Polynomial.X ^ r
  have hdegL : L.natDegree ≤ p - 1 := by
    calc L.natDegree ≤ ∑ m ∈ (Finset.range p).erase a,
          (Polynomial.X - Polynomial.C (m : ZMod p)).natDegree := Polynomial.natDegree_prod_le _ _
      _ = p - 1 := by
        rw [Finset.sum_congr rfl fun m _ ↦ Polynomial.natDegree_X_sub_C _, Finset.sum_const,
          smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_range.mpr ha_lt),
          Finset.card_range]
  have hdegR : R.natDegree ≤ p - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_Icc.mp hr).2
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq L R Function.injective_id (fun x ↦ ?_)
    (by rw [ZMod.card]; omega)
  dsimp only [id]
  have hL : L.eval x = if x.val = a then -1 else 0 := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      prod_erase_sub_natCast_eq_ite ha_lt x]
  have hR : R.eval x = ∑ r ∈ Finset.Icc 1 (p - 1), (a : ZMod p) ^ (p - 1 - r) * x ^ r := by
    rw [← Polynomial.coe_evalRingHom x]
    simp only [R, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
  rw [hL, hR]
  by_cases hxa : x.val = a
  · simp only [hxa, ↓reduceIte]
    have hx : x = (a : ZMod p) := by rw [← hxa, ZMod.natCast_zmod_val]
    rw [hx]
    have hterm : ∀ r ∈ Finset.Icc 1 (p - 1),
        (a : ZMod p) ^ (p - 1 - r) * (a : ZMod p) ^ r = 1 := fun r hr ↦ by
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hr).2,
        ZMod.pow_card_sub_one_eq_one ha_ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
      show p - 1 + 1 - 1 = p - 1 by omega, nsmul_one, Nat.cast_sub (by omega),
      ZMod.natCast_self, Nat.cast_one, zero_sub]
  · simp only [hxa, ↓reduceIte]
    by_cases hx0 : x = 0
    · subst hx0; symm
      exact Finset.sum_eq_zero fun r hr ↦ by
        rw [zero_pow (by have := (Finset.mem_Icc.mp hr).1; omega), mul_zero]
    · have hx_ne_a : x - (a : ZMod p) ≠ 0 := by
        rw [sub_ne_zero]; exact fun heq ↦ hxa (heq ▸ ZMod.val_natCast_of_lt ha_lt)
      suffices (x - (a : ZMod p)) *
          (∑ r ∈ Finset.Icc 1 (p - 1), (a : ZMod p) ^ (p - 1 - r) * x ^ r) = 0 from
        ((mul_eq_zero.mp this).resolve_left hx_ne_a).symm
      have htele : ∀ n ≤ p - 1, (x - (a : ZMod p)) *
          (∑ r ∈ Finset.Icc 1 n, (a : ZMod p) ^ (p - 1 - r) * x ^ r) =
          (a : ZMod p) ^ (p - 1 - n) * x ^ (n + 1) - (a : ZMod p) ^ (p - 1) * x := fun n hn ↦ by
        induction n with
        | zero => simp
        | succ m ihm =>
          have hpow : (a : ZMod p) ^ (p - 1 - m) =
              (a : ZMod p) * (a : ZMod p) ^ (p - 1 - (m + 1)) := by
            rw [← pow_succ']; congr 1; omega
          rw [sum_Icc_one_succ, mul_add, ihm (by omega), hpow]; ring
      rw [htele (p - 1) le_rfl, Nat.sub_self, pow_zero, one_mul, show p - 1 + 1 = p by omega,
        ZMod.pow_card, ZMod.pow_card_sub_one_eq_one ha_ne, one_mul, sub_self]

private lemma mvPoly_lagrange_eq_sum {p a : ℕ} [Fact p.Prime] (i : Fin 2)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 1) :
    (∏ m ∈ (Finset.range p).erase a,
      (MvPolynomial.X i - MvPolynomial.C (m : ZMod p) : MvPolynomial (Fin 2) (ZMod p))) =
      ∑ r ∈ Finset.Icc 1 (p - 1),
        MvPolynomial.C ((a : ZMod p) ^ (p - 1 - r)) * MvPolynomial.X i ^ r := by
  simpa [map_prod, map_sum, Polynomial.aeval_C] using
    congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod p)))
      (univ_poly_lagrange_eq_sum ha1 ha2)

private lemma coeff_X0_pow_mul_X1_pow {R : Type*} [CommSemiring R] (r s : ℕ) (d : Fin 2 →₀ ℕ) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ r *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ s).coeff d =
      if r = d 0 ∧ s = d 1 then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  have heq : (Finsupp.single (0 : Fin 2) r + Finsupp.single (1 : Fin 2) s = d) ↔
      r = d 0 ∧ s = d 1 :=
    ⟨fun h ↦ by subst h; simp, fun ⟨hr, hs⟩ ↦ by subst hr hs; ext idx; fin_cases idx <;> simp⟩
  simp only [heq]

/-- Explicit coefficient formula for `carryPoly p` at any multi-index `d : Fin 2 →₀ ℕ`. -/
theorem coeff_carryPoly (p : ℕ) [Fact p.Prime] (d : Fin 2 →₀ ℕ) :
    (carryPoly p).coeff d =
      if 1 ≤ d 0 ∧ d 0 ≤ p - 1 ∧ 1 ≤ d 1 ∧ d 1 ≤ p - 1 then
        ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc (p - a) (p - 1),
          (a : ZMod p) ^ (p - 1 - d 0) * (b : ZMod p) ^ (p - 1 - d 1)
      else 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [carryPoly_def]
  have hexp : ∀ a ∈ Finset.Icc 1 (p - 1), ∀ b ∈ Finset.Icc (p - a) (p - 1),
      ((∏ m ∈ (Finset.range p).erase a,
          (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (m : ZMod p))) *
       (∏ m ∈ (Finset.range p).erase b,
          (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (m : ZMod p)))).coeff d =
      if 1 ≤ d 0 ∧ d 0 ≤ p - 1 ∧ 1 ≤ d 1 ∧ d 1 ≤ p - 1 then
        (a : ZMod p) ^ (p - 1 - d 0) * (b : ZMod p) ^ (p - 1 - d 1) else 0 := by
    intro a ha b hb
    rw [Finset.mem_Icc] at ha hb
    rw [mvPoly_lagrange_eq_sum 0 ha.1 ha.2, mvPoly_lagrange_eq_sum 1 (by omega) hb.2,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_sum]
    have hterm : ∀ r ∈ Finset.Icc 1 (p - 1), ∀ s ∈ Finset.Icc 1 (p - 1),
        (((MvPolynomial.C ((a : ZMod p) ^ (p - 1 - r)) * MvPolynomial.X (0 : Fin 2) ^ r) *
          (MvPolynomial.C ((b : ZMod p) ^ (p - 1 - s)) * MvPolynomial.X (1 : Fin 2) ^ s))).coeff d =
          if r = d 0 ∧ s = d 1 then
            (a : ZMod p) ^ (p - 1 - r) * (b : ZMod p) ^ (p - 1 - s) else 0 := fun r _ s _ ↦ by
      have hmul : (MvPolynomial.C ((a : ZMod p) ^ (p - 1 - r)) *
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ^ r) *
          (MvPolynomial.C ((b : ZMod p) ^ (p - 1 - s)) * MvPolynomial.X (1 : Fin 2) ^ s) =
          MvPolynomial.C ((a : ZMod p) ^ (p - 1 - r) * (b : ZMod p) ^ (p - 1 - s)) *
            (MvPolynomial.X (0 : Fin 2) ^ r * MvPolynomial.X (1 : Fin 2) ^ s) := by
        rw [map_mul]; ring
      rw [hmul, MvPolynomial.coeff_C_mul, coeff_X0_pow_mul_X1_pow]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ hterm r hr s hs]
    by_cases hbounds : 1 ≤ d 0 ∧ d 0 ≤ p - 1 ∧ 1 ≤ d 1 ∧ d 1 ≤ p - 1
    · simp only [hbounds, and_self, ↓reduceIte]
      rcases hbounds with ⟨hd0, hd0', hd1, hd1'⟩
      rw [Finset.sum_eq_single (d 0)]
      · rw [Finset.sum_eq_single (d 1)]
        · simp
        · intro s _ hs; simp [hs]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hd1, hd1'⟩) hnot
      · intro r _ hr; exact Finset.sum_eq_zero fun s _ ↦ by simp [hr]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hd0, hd0'⟩) hnot
    · simp only [hbounds, ↓reduceIte]
      refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hr hs
      simp [show ¬ (r = d 0 ∧ s = d 1) from fun ⟨hr0, hs1⟩ ↦
        hbounds ⟨hr0 ▸ hr.1, hr0 ▸ hr.2, hs1 ▸ hs.1, hs1 ▸ hs.2⟩]
  rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hexp a ha b hb]
  split_ifs <;> simp

/-- Every monomial `d ∈ (carryPoly p).support` satisfies `1 ≤ d 0, d 1 ≤ p - 1`. -/
theorem bounds_of_mem_support_carryPoly {p : ℕ} [Fact p.Prime] {d : Fin 2 →₀ ℕ}
    (hd : d ∈ (carryPoly p).support) : 1 ≤ d 0 ∧ d 0 ≤ p - 1 ∧ 1 ≤ d 1 ∧ d 1 ≤ p - 1 := by
  rw [MvPolynomial.mem_support_iff, coeff_carryPoly] at hd; by_contra hnot; simp [hnot] at hd

/-- Explicit coefficient formula $c_{r, s}$ of `carryPoly p` on `1 ≤ d 0, d 1 ≤ p - 1`. -/
theorem coeff_carryPoly_of_bounds {p : ℕ} [Fact p.Prime] {d : Fin 2 →₀ ℕ}
    (h0 : 1 ≤ d 0) (h0' : d 0 ≤ p - 1) (h1 : 1 ≤ d 1) (h1' : d 1 ≤ p - 1) :
    (carryPoly p).coeff d = ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc (p - a) (p - 1),
      (a : ZMod p) ^ (p - 1 - d 0) * (b : ZMod p) ^ (p - 1 - d 1) := by
  rw [coeff_carryPoly]; simp only [h0, h0', h1, h1', and_self, ↓reduceIte]

private instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

private instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- At `p = 2`, the effective degree support of `carryPoly 2` is `{2}`. -/
@[simp, grind =] theorem carryDegSupport_two : carryDegSupport 2 = {2} := by
  ext ℓ; rw [mem_carryDegSupport_iff, Finset.mem_singleton]
  refine ⟨fun ⟨d, hd, _⟩ ↦ by have := bounds_of_mem_support_carryPoly hd; omega, ?_⟩
  rintro rfl
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hd0 : d 0 = 1 := by simp [d]
  have hd1 : d 1 = 1 := by simp [d]
  refine ⟨d, ?_, by omega⟩
  rw [MvPolynomial.mem_support_iff,
    coeff_carryPoly_of_bounds (by omega) (by omega) (by omega) (by omega), hd0, hd1]; decide

private lemma sum_Icc_pow_eq_ite {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (∑ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p) ^ k) = if p - 1 ∣ k then -1 else 0 := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbij : (∑ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p) ^ k) =
      ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ k) := by
    refine Finset.sum_bij
      (fun a ha ↦ Units.mk0 (a : ZMod p)
        (natCast_ne_zero_of_pos_lt (Finset.mem_Icc.mp ha).1
          (by have := (Finset.mem_Icc.mp ha).2; omega)))
      (fun _ _ ↦ Finset.mem_univ _) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_) (fun u _ ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at ha₁ ha₂
      have hv := congrArg ZMod.val (show (a₁ : ZMod p) = a₂ by simpa using congrArg Units.val h)
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    · have hu_pos : 1 ≤ (u : ZMod p).val := Nat.pos_of_ne_zero fun h0 ↦
        u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero])
      refine ⟨(u : ZMod p).val, Finset.mem_Icc.mpr ⟨hu_pos, by have := ZMod.val_lt u.1; omega⟩, ?_⟩
      ext; simp only [Units.val_mk0, ZMod.natCast_zmod_val]
  rw [hbij, FiniteField.sum_pow_units (ZMod p) k, ZMod.card]

private lemma two_mul_coeff_carryPoly_of_even {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {d : Fin 2 →₀ ℕ} (h0 : 1 ≤ d 0) (h0' : d 0 ≤ p - 1) (h1 : 1 ≤ d 1) (h1' : d 1 ≤ p - 1)
    (heven : Even (d 0 + d 1)) :
    2 * (carryPoly p).coeff d =
      if d 0 + d 1 = p - 1 then (-1 : ZMod p) ^ (d 0 + 1) else 0 := by
  have hp_ge : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; rcases hp with ⟨k, hk⟩; omega
  rw [coeff_carryPoly_of_bounds h0 h0' h1 h1']
  set u := p - 1 - d 0; set v := p - 1 - d 1
  set S : ZMod p := ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc (p - a) (p - 1),
    (a : ZMod p) ^ u * (b : ZMod p) ^ v
  have huv_even : Even (u + v) := by
    rcases hp with ⟨k, hk⟩; rcases heven with ⟨m, hm⟩; refine ⟨2 * k - m, ?_⟩; dsimp [u, v]; omega
  have hS_rev : S = ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - a),
      (a : ZMod p) ^ u * (b : ZMod p) ^ v := by
    dsimp [S]
    rw [sum_Icc_sub_rev p (by omega) (by omega), show p - (p - 1) = 1 by omega]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    rw [show p - (p - a) = a by omega, sum_Icc_sub_rev p (by omega) (by omega),
      show p - (p - 1) = 1 by omega]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    have ha_neg : ((p - a : ℕ) : ZMod p) = (-1 : ZMod p) * (a : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    have hb_neg : ((p - b : ℕ) : ZMod p) = (-1 : ZMod p) * (b : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    rw [ha_neg, hb_neg, mul_pow, mul_pow,
      show (-1 : ZMod p) ^ u * (a : ZMod p) ^ u * ((-1 : ZMod p) ^ v * (b : ZMod p) ^ v) =
        ((-1 : ZMod p) ^ u * (-1 : ZMod p) ^ v) * ((a : ZMod p) ^ u * (b : ZMod p) ^ v) by ring,
      ← pow_add, huv_even.neg_one_pow, one_mul]
  have h2S : 2 * S = (∑ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p) ^ u) *
      (∑ b ∈ Finset.Icc 1 (p - 1), (b : ZMod p) ^ v) +
      (-1 : ZMod p) ^ v * ∑ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p) ^ (u + v) := by
    rw [two_mul]; conv_lhs => rhs; rw [hS_rev]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ a ∈ Finset.Icc 1 (p - 1),
        (∑ b ∈ Finset.Icc (p - a) (p - 1), (a : ZMod p) ^ u * (b : ZMod p) ^ v) +
          (∑ b ∈ Finset.Icc 1 (p - a), (a : ZMod p) ^ u * (b : ZMod p) ^ v) =
          (a : ZMod p) ^ u * (∑ b ∈ Finset.Icc 1 (p - 1), (b : ZMod p) ^ v) +
            (-1 : ZMod p) ^ v * (a : ZMod p) ^ (u + v) := fun a ha ↦ by
      rw [Finset.mem_Icc] at ha
      have hunion : Finset.Icc (p - a) (p - 1) ∪ Finset.Icc 1 (p - a) = Finset.Icc 1 (p - 1) := by
        ext b; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hinter : Finset.Icc (p - a) (p - 1) ∩ Finset.Icc 1 (p - a) = {p - a} := by
        ext b; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]; omega
      have hcast : ((p - a : ℕ) : ZMod p) = (-1 : ZMod p) * (a : ZMod p) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
      rw [← Finset.sum_union_inter, hunion, hinter, Finset.sum_singleton, ← Finset.mul_sum,
        hcast, mul_pow, pow_add]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [h2S, sum_Icc_pow_eq_ite u, sum_Icc_pow_eq_ite v, sum_Icc_pow_eq_ite (u + v)]
  by_cases htop : d 0 = p - 1 ∧ d 1 = p - 1
  · simp [show u = 0 by omega, show v = 0 by omega, show d 0 + d 1 ≠ p - 1 by omega]
  · have hprod0 : (if p - 1 ∣ u then (-1 : ZMod p) else 0) *
        (if p - 1 ∣ v then (-1 : ZMod p) else 0) = 0 := by
      by_cases hu0 : u = 0
      · simp [Nat.not_dvd_of_pos_of_lt (by omega : 0 < v) (by omega : v < p - 1)]
      · simp [Nat.not_dvd_of_pos_of_lt (by omega : 0 < u) (by omega : u < p - 1)]
    rw [hprod0, zero_add]
    by_cases hsum_eq : d 0 + d 1 = p - 1
    · have huv_eq : u + v = p - 1 := by dsimp [u, v]; omega
      have hv_eq : v = d 0 := by dsimp [v]; omega
      rw [huv_eq]; simp only [hsum_eq, dvd_refl, ↓reduceIte, hv_eq, pow_succ, mul_neg, mul_one]
    · have huv_ndvd : ¬ p - 1 ∣ u + v := by
        rintro ⟨q, hq⟩; dsimp [u, v] at hq
        rcases q with _ | _ | q
        · omega
        · omega
        · have := Nat.mul_le_mul_left (p - 1) (by omega : 2 ≤ q + 1 + 1); omega
      simp [hsum_eq, huv_ndvd]

private lemma sum_pow_mul_sum_Icc_eq_zero {p : ℕ} [Fact p.Prime] :
    ∀ v u : ℕ, u + v + 1 < p - 1 →
      (∑ a ∈ Finset.Icc 1 (p - 1),
        (a : ZMod p) ^ u * ∑ j ∈ Finset.Icc 1 a, (j : ZMod p) ^ v) = 0 := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro u huv
    have hv1_ne : ((v + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
    let β (k : ℕ) : ZMod p := (-1 : ZMod p) ^ (v + 1 - k) * ((v + 1).choose k : ZMod p)
    have htele : ∀ a : ℕ, (a : ZMod p) ^ (v + 1) =
        ((v + 1 : ℕ) : ZMod p) * (∑ j ∈ Finset.Icc 1 a, (j : ZMod p) ^ v) -
          ∑ k ∈ Finset.range v, β k * ∑ j ∈ Finset.Icc 1 a, (j : ZMod p) ^ k := fun a ↦ by
      have hstep : ∀ n : ℕ, (n : ZMod p) ^ (v + 1) =
          ∑ j ∈ Finset.Icc 1 n, ((j : ZMod p) ^ (v + 1) - ((j : ZMod p) - 1) ^ (v + 1)) :=
        fun n ↦ by
          induction n with
          | zero => simp
          | succ m ihm => rw [sum_Icc_one_succ, ← ihm]; push_cast; ring
      have hbinom : ∀ x : ZMod p, x ^ (v + 1) - (x - 1) ^ (v + 1) =
          ((v + 1 : ℕ) : ZMod p) * x ^ v - ∑ k ∈ Finset.range v, β k * x ^ k := fun x ↦ by
        have hexp : (x - 1) ^ (v + 1) = ∑ k ∈ Finset.range (v + 2),
            x ^ k * (-1 : ZMod p) ^ (v + 1 - k) * ((v + 1).choose k : ZMod p) := by
          simpa [sub_eq_add_neg] using add_pow x (-1 : ZMod p) (v + 1)
        rw [hexp, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
          show v + 1 - v = 1 by omega, pow_one, Nat.choose_succ_self_right]
        rw [Finset.sum_congr rfl fun k _ ↦ (by dsimp [β]; ring :
          x ^ k * (-1 : ZMod p) ^ (v + 1 - k) * ((v + 1).choose k : ZMod p) = β k * x ^ k)]
        push_cast; ring
      rw [hstep a]; simp_rw [hbinom, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    have hlhs0 : (∑ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p) ^ (u + (v + 1))) = 0 := by
      have hndvd : ¬ p - 1 ∣ u + (v + 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [sum_Icc_pow_eq_ite]; simp only [hndvd, ↓reduceIte]
    have hexp_sum : (∑ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p) ^ (u + (v + 1))) =
        ((v + 1 : ℕ) : ZMod p) *
          (∑ a ∈ Finset.Icc 1 (p - 1),
            (a : ZMod p) ^ u * ∑ j ∈ Finset.Icc 1 a, (j : ZMod p) ^ v) -
        ∑ k ∈ Finset.range v, β k *
          (∑ a ∈ Finset.Icc 1 (p - 1),
            (a : ZMod p) ^ u * ∑ j ∈ Finset.Icc 1 a, (j : ZMod p) ^ k) := by
      have hterm_a : ∀ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p) ^ (u + (v + 1)) =
          (a : ZMod p) ^ u * (((v + 1 : ℕ) : ZMod p) * ∑ j ∈ Finset.Icc 1 a, (j : ZMod p) ^ v) -
          (a : ZMod p) ^ u * ∑ k ∈ Finset.range v, β k * ∑ j ∈ Finset.Icc 1 a, (j : ZMod p) ^ k :=
        fun a _ ↦ by rw [pow_add, htele a, mul_sub]
      rw [Finset.sum_congr rfl hterm_a, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hrhs0 : (∑ k ∈ Finset.range v, β k *
        (∑ a ∈ Finset.Icc 1 (p - 1),
          (a : ZMod p) ^ u * ∑ j ∈ Finset.Icc 1 a, (j : ZMod p) ^ k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [ih k (Finset.mem_range.mp hk) u (by have := Finset.mem_range.mp hk; omega), mul_zero]
    rw [hlhs0, hrhs0, sub_zero] at hexp_sum
    exact (mul_eq_zero.mp hexp_sum.symm).resolve_left hv1_ne

private lemma coeff_carryPoly_eq_zero_of_gt {p : ℕ} [Fact p.Prime] {d : Fin 2 →₀ ℕ}
    (hgt : p < d 0 + d 1) : (carryPoly p).coeff d = 0 := by
  by_cases hbounds : 1 ≤ d 0 ∧ d 0 ≤ p - 1 ∧ 1 ≤ d 1 ∧ d 1 ≤ p - 1
  · rcases hbounds with ⟨h0, h0', h1, h1'⟩
    rw [coeff_carryPoly_of_bounds h0 h0' h1 h1']
    set u := p - 1 - d 0; set v := p - 1 - d 1
    have hrewrite : (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc (p - a) (p - 1),
        (a : ZMod p) ^ u * (b : ZMod p) ^ v) =
        (-1 : ZMod p) ^ v * ∑ a ∈ Finset.Icc 1 (p - 1),
          (a : ZMod p) ^ u * ∑ j ∈ Finset.Icc 1 a, (j : ZMod p) ^ v := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_Icc] at ha
      rw [← Finset.mul_sum, sum_Icc_sub_rev p (by omega) (by omega),
        show p - (p - 1) = 1 by omega, show p - (p - a) = a by omega]
      have hterm : ∀ j ∈ Finset.Icc 1 a, ((p - j : ℕ) : ZMod p) ^ v =
          (-1 : ZMod p) ^ v * (j : ZMod p) ^ v := fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        rw [show ((p - j : ℕ) : ZMod p) = (-1 : ZMod p) * (j : ZMod p) by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring, mul_pow]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring
    rw [hrewrite, sum_pow_mul_sum_Icc_eq_zero v u (by omega), mul_zero]
  · rw [coeff_carryPoly]; simp [hbounds]

/-- For every odd prime `p`, both `p - 1` and `p` belong to `carryDegSupport p`. -/
theorem pair_subset_carryDegSupport {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    ({p - 1, p} : Finset ℕ) ⊆ carryDegSupport p := by
  have hp_ge : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; rcases hp with ⟨k, hk⟩; omega
  intro ℓ hℓ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with hℓ | hℓ <;> subst ℓ
  · rw [mem_carryDegSupport_iff]
    let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (p - 2)
    have hd0 : d 0 = 1 := by simp [d]
    have hd1 : d 1 = p - 2 := by simp [d]
    refine ⟨d, MvPolynomial.mem_support_iff.mpr fun hc0 ↦ ?_, by omega⟩
    have heven : Even (d 0 + d 1) := by rcases hp with ⟨k, hk⟩; exact ⟨k, by omega⟩
    have h2c := two_mul_coeff_carryPoly_of_even hp (d := d)
      (by omega) (by omega) (by omega) (by omega) heven
    rw [hc0, mul_zero, show d 0 + d 1 = p - 1 by omega] at h2c
    simp only [↓reduceIte, hd0, show (-1 : ZMod p) ^ (1 + 1) = 1 by ring] at h2c
    exact one_ne_zero h2c.symm
  · rw [mem_carryDegSupport_iff]
    let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (p - 1)
    have hd0 : d 0 = 1 := by simp [d]
    have hd1 : d 1 = p - 1 := by simp [d]
    refine ⟨d, ?_, by omega⟩
    rw [MvPolynomial.mem_support_iff,
      coeff_carryPoly_of_bounds (by omega) (by omega) (by omega) (by omega), hd0, hd1, Nat.sub_self]
    have hterm : ∀ a ∈ Finset.Icc 1 (p - 1),
        (∑ b ∈ Finset.Icc (p - a) (p - 1), (a : ZMod p) ^ (p - 1 - 1) * (b : ZMod p) ^ 0) = 1 :=
      fun a ha ↦ by
        rw [Finset.mem_Icc] at ha
        simp only [pow_zero, mul_one, Finset.sum_const, Nat.card_Icc,
          show p - 1 + 1 - (p - a) = a by omega, nsmul_eq_mul]
        rw [mul_comm, ← pow_succ, show p - 1 - 1 + 1 = p - 1 by omega,
          ZMod.pow_card_sub_one_eq_one (natCast_ne_zero_of_pos_lt ha.1 (by omega))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
      show p - 1 + 1 - 1 = p - 1 by omega, nsmul_one, Nat.cast_sub (by omega),
      ZMod.natCast_self, Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero

/-- For every odd prime `p`, `carryDegSupport p ⊆ carryDegBoundSet p`. -/
theorem carryDegSupport_subset_carryDegBoundSet {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    carryDegSupport p ⊆ carryDegBoundSet p := by
  have hp_ge : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; rcases hp with ⟨k, hk⟩; omega
  have hp2_ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_lt (p := p) (a := 2) (by omega) (by omega)
  intro ℓ hℓ
  rcases mem_carryDegSupport_iff.mp hℓ with ⟨d, hd, rfl⟩
  rcases bounds_of_mem_support_carryPoly hd with ⟨h0, h0', h1, h1'⟩
  have hle_p : d 0 + d 1 ≤ p := by
    by_contra hnot_le
    exact MvPolynomial.mem_support_iff.mp hd (coeff_carryPoly_eq_zero_of_gt (not_le.mp hnot_le))
  rw [mem_carryDegBoundSet_iff]
  rcases Nat.even_or_odd (d 0 + d 1) with heven | ⟨i, hi⟩
  · right; by_contra hne
    have h2c := two_mul_coeff_carryPoly_of_even hp h0 h0' h1 h1' heven
    simp only [hne, ↓reduceIte] at h2c
    exact MvPolynomial.mem_support_iff.mp hd ((mul_eq_zero.mp h2c).resolve_left hp2_ne)
  · left; rcases hp with ⟨m, hm⟩; exact ⟨i, ⟨by omega, by omega⟩, by omega⟩

/-- At `p = 3`, `carryDegSupport 3` equals `carryDegBoundSet 3 = {2, 3}`. -/
@[simp, grind =] theorem carryDegSupport_three : carryDegSupport 3 = carryDegBoundSet 3 := by
  have hodd : Odd 3 := by decide
  refine Finset.Subset.antisymm (carryDegSupport_subset_carryDegBoundSet hodd) ?_
  exact (show carryDegBoundSet 3 = {2, 3} by decide) ▸ pair_subset_carryDegSupport hodd

/-- At `p = 5`, `carryDegSupport 5` equals `carryDegBoundSet 5 = {3, 4, 5}`. -/
@[simp, grind =] theorem carryDegSupport_five : carryDegSupport 5 = carryDegBoundSet 5 := by
  have hodd : Odd 5 := by decide
  refine Finset.Subset.antisymm (carryDegSupport_subset_carryDegBoundSet hodd) ?_
  rw [show carryDegBoundSet 5 = insert 3 {4, 5} by decide, Finset.insert_subset_iff]
  refine ⟨mem_carryDegSupport_iff.mpr ?_, pair_subset_carryDegSupport hodd⟩
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  have hd0 : d 0 = 1 := by simp [d]
  have hd1 : d 1 = 2 := by simp [d]
  refine ⟨d, ?_, by omega⟩
  rw [MvPolynomial.mem_support_iff,
    coeff_carryPoly_of_bounds (by omega) (by omega) (by omega) (by omega), hd0, hd1]; decide

end CarryPoly

/-! ### 3. Multilinear carry extraction -/

section MultilinearExtraction

private lemma sum_units_inv_pow_mul_pow {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    (∑ x : (ZMod p)ˣ, (((x⁻¹ ^ a * x ^ b : (ZMod p)ˣ) : ZMod p))) =
      if a % (p - 1) = b % (p - 1) then -1 else 0 := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  set ra := a % (p - 1); set rb := b % (p - 1)
  have hra_lt : ra < p - 1 := Nat.mod_lt a (by omega)
  have hrb_lt : rb < p - 1 := Nat.mod_lt b (by omega)
  have hunit_pow : ∀ x : (ZMod p)ˣ, x ^ (p - 1) = 1 := fun x ↦ by
    ext; simpa using ZMod.pow_card_sub_one_eq_one x.ne_zero
  have hpow_mod : ∀ (x : (ZMod p)ˣ) (n : ℕ), x ^ n = x ^ (n % (p - 1)) := fun x n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n (p - 1)]
    rw [pow_add, pow_mul, hunit_pow x, one_pow, one_mul]
  have hterm : ∀ x : (ZMod p)ˣ,
      (((x⁻¹ ^ a * x ^ b : (ZMod p)ˣ) : ZMod p)) = (x : ZMod p) ^ (p - 1 - ra + rb) := fun x ↦ by
    have ha_eq : x⁻¹ ^ a = x ^ (p - 1 - ra) := by
      rw [inv_pow, hpow_mod x a]
      exact inv_eq_of_mul_eq_one_right
        (by rw [← pow_add, show ra + (p - 1 - ra) = p - 1 by omega, hunit_pow x])
    have hb_eq : x ^ b = x ^ rb := hpow_mod x b
    rw [ha_eq, hb_eq, ← pow_add, Units.val_pow_eq_pow_val]
  simp_rw [hterm]
  rw [FiniteField.sum_pow_units (ZMod p) (p - 1 - ra + rb), ZMod.card]
  have hdvd_iff : p - 1 ∣ p - 1 - ra + rb ↔ ra = rb := by
    refine ⟨?_, fun h ↦ ⟨1, by omega⟩⟩
    rintro ⟨q, hq⟩; rcases q with _ | _ | q
    · omega
    · omega
    · have := Nat.mul_le_mul_left (p - 1) (by omega : 2 ≤ q + 1 + 1); dsimp [ra, rb] at *; omega
  simp [hdvd_iff]

private lemma mod_eq_iff_of_mem_carryDegBoundSet {p : ℕ} (hp : Odd p) (hp_ge : 3 ≤ p)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ∈ carryDegBoundSet p) (hm₂ : m₂ ∈ carryDegBoundSet p) :
    m₁ % (p - 1) = m₂ % (p - 1) ↔ m₁ = m₂ := by
  refine ⟨fun hmod ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases hp with ⟨k, hk⟩
  have hval : ∀ {m : ℕ}, m ∈ carryDegBoundSet p →
      (m = 2 * k ∧ m % (2 * k) = 0) ∨ (m = 2 * k + 1 ∧ m % (2 * k) = 1) ∨
        (3 ≤ m ∧ m < 2 * k ∧ m % (2 * k) = m) := by
    intro m hm; rw [mem_carryDegBoundSet_iff] at hm
    rcases hm with ⟨i, ⟨hi1, hik⟩, rfl⟩ | rfl
    · by_cases hik' : i = (p - 1) / 2
      · right; left; refine ⟨by omega, ?_⟩
        rw [show 1 + 2 * i = 1 + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · right; right; exact ⟨by omega, by omega, Nat.mod_eq_of_lt (by omega)⟩
    · left; exact ⟨by omega, by rw [show p - 1 = 2 * k by omega, Nat.mod_self]⟩
  have hv1 := hval hm₁; have hv2 := hval hm₂
  rw [show p - 1 = 2 * k by omega] at hmod; omega

private lemma sum_powerset_neg_one_pow {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (U I : Finset α) (hIU : I ⊆ U) :
    (∑ S ∈ U.powerset with I ⊆ S, (-1 : R) ^ (#U - #S)) = if I = U then 1 else 0 := by
  have hbij : (∑ S ∈ U.powerset with I ⊆ S, (-1 : R) ^ (#U - #S)) =
      ∑ T ∈ (U \ I).powerset, (-1 : R) ^ (#(U \ I) - #T) :=
    Finset.sum_bij (fun S _ ↦ S \ I)
      (fun S hS ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) le_rfl))
      (fun S₁ hS₁ S₂ hS₂ heq ↦ by
        rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
          ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2, heq])
      (fun T hT ↦ ⟨T ∪ I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset) hIU),
        Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right
          (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hT) disjoint_sdiff_self_left)⟩)
      fun S hS ↦ by
        have := Finset.card_sdiff_add_card_eq_card hIU
        have := Finset.card_sdiff_add_card_eq_card (Finset.mem_filter.mp hS).2
        congr 1; omega
  have hprod := Finset.prod_add (fun _ ↦ (1 : R)) (fun _ ↦ (-1 : R)) (U \ I)
  simp only [add_neg_cancel, Finset.prod_const, one_pow, one_mul] at hprod
  rw [hbij, Finset.sum_congr rfl fun T hT ↦ by
    rw [← Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)], ← hprod]
  by_cases hEq : I = U
  · subst hEq; simp
  · have hne : #(U \ I) ≠ 0 := Finset.card_ne_zero.mpr (Finset.sdiff_nonempty.mpr
      fun hUI ↦ hEq (Finset.Subset.antisymm hIU hUI))
    simp [hEq, zero_pow hne]

private lemma factorial_mul_prod_eq_sum_pow {R : Type*} [CommRing R] (r : ℕ) (x : Fin r → R) :
    (r.factorial : R) * ∏ i : Fin r, x i =
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, (-1 : R) ^ (r - #S) * (∑ i ∈ S, x i) ^ r := by
  classical
  have hexp : ∀ S : Finset (Fin r), (∑ i ∈ S, x i) ^ r =
      ∑ f : Fin r → Fin r, if Finset.univ.image f ⊆ S then ∏ j : Fin r, x (f j) else 0 :=
    fun S ↦ by
      rw [Finset.sum_pow', ← Finset.sum_filter]
      congr 1; ext f; simp [Fintype.mem_piFinset, Finset.image_subset_iff]
  simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ f : Fin r → Fin r,
      (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
        (-1 : R) ^ (r - #S) * (if Finset.univ.image f ⊆ S then ∏ j : Fin r, x (f j) else 0)) =
        if Function.Bijective f then ∏ i : Fin r, x i else 0 := fun f ↦ by
    have hfilt : (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
        (-1 : R) ^ (r - #S) * (if Finset.univ.image f ⊆ S then ∏ j : Fin r, x (f j) else 0)) =
        (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset with Finset.univ.image f ⊆ S,
          (-1 : R) ^ (#(Finset.univ : Finset (Fin r)) - #S)) * ∏ j : Fin r, x (f j) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp [Fintype.card_fin]
    rw [hfilt, sum_powerset_neg_one_pow Finset.univ (Finset.univ.image f) (Finset.subset_univ _)]
    have hbij_iff : Finset.univ.image f = Finset.univ ↔ Function.Bijective f := by
      rw [Fintype.bijective_iff_surjective_and_card]
      simp only [Fintype.card_fin, and_true, Finset.ext_iff, Finset.mem_image, Finset.mem_univ,
        true_and, iff_true]; rfl
    simp only [hbij_iff]
    split_ifs with hbij
    · rw [one_mul]; exact Equiv.prod_comp (Equiv.ofBijective f hbij) x
    · rw [zero_mul]
  simp_rw [hinner]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
  have hcard : #({f : Fin r → Fin r | Function.Bijective f} : Finset (Fin r → Fin r)) =
      Fintype.card (Equiv.Perm (Fin r)) := by
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun f hf ↦ Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun f₁ _ f₂ _ heq ↦ funext fun i ↦ congrFun (congrArg DFunLike.coe heq) i)
      fun e _ ↦ ⟨⇑e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩, by ext; rfl⟩
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

private lemma evalCarryPoly_word_eq_sum {p : ℕ} {ι : Type*} (u v : ι → ZMod p) :
    (fun i ↦ evalCarryPoly p (u i) (v i)) =
      ∑ d ∈ (carryPoly p).support, (carryPoly p).coeff d • (u ^ d 0 * v ^ d 1) := by
  ext i; rw [evalCarryPoly_def, MvPolynomial.eval_eq', Finset.sum_apply]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Fin.prod_univ_two]; simp

private lemma evalCarryPoly_two_eq_mul (x y : ZMod 2) : evalCarryPoly 2 x y = x * y := by
  rw [evalCarryPoly_eq_ite]; fin_cases x <;> fin_cases y <;> decide

private noncomputable def homogCarryWord (p m : ℕ) {ι : Type*} (u v : ι → ZMod p) : ι → ZMod p :=
  ∑ d ∈ (carryPoly p).support with d 0 + d 1 = m, (carryPoly p).coeff d • (u ^ d 0 * v ^ d 1)

private lemma homogCarryWord_mem_of_odd {p : ℕ} [Fact p.Prime] (hp : Odd p) {ι : Type*}
    {V K : Submodule (ZMod p) (ι → ZMod p)}
    (hVK : ∀ u ∈ V, ∀ v ∈ V, (fun i ↦ evalCarryPoly p (u i) (v i)) ∈ K)
    {ℓ : ℕ} (hℓ : ℓ ∈ carryDegSupport p) {u v : ι → ZMod p} (hu : u ∈ V) (hv : v ∈ V) :
    homogCarryWord p ℓ u v ∈ K := by
  classical
  have hp_ge : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; rcases hp with ⟨k, hk⟩; omega
  have hdecomp : ∀ u' v' : ι → ZMod p, (fun i ↦ evalCarryPoly p (u' i) (v' i)) =
      ∑ m ∈ carryDegSupport p, homogCarryWord p m u' v' := fun u' v' ↦ by
    rw [evalCarryPoly_word_eq_sum]; dsimp [homogCarryWord, carryDegSupport]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ hd ↦ Finset.mem_image_of_mem _ hd)]
  have hscale : ∀ (x : (ZMod p)ˣ) (m : ℕ),
      homogCarryWord p m ((x : ZMod p) • u) ((x : ZMod p) • v) =
        ((x : ZMod p) ^ m) • homogCarryWord p m u v := fun x m ↦ by
    dsimp [homogCarryWord]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    ext i; simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
    rw [mul_pow, mul_pow, ← (Finset.mem_filter.mp hd).2, pow_add]; ring
  have hcomb_mem : -(∑ x : (ZMod p)ˣ, (((x⁻¹ ^ ℓ : (ZMod p)ˣ) : ZMod p)) •
      (fun i ↦ evalCarryPoly p (((x : ZMod p) • u) i) (((x : ZMod p) • v) i))) ∈ K :=
    K.neg_mem (K.sum_mem fun x _ ↦ K.smul_mem _ (hVK _ (V.smul_mem _ hu) _ (V.smul_mem _ hv)))
  have hcomb_eq : -(∑ x : (ZMod p)ˣ, (((x⁻¹ ^ ℓ : (ZMod p)ˣ) : ZMod p)) •
      (fun i ↦ evalCarryPoly p (((x : ZMod p) • u) i) (((x : ZMod p) • v) i))) =
      homogCarryWord p ℓ u v := by
    simp_rw [hdecomp, Finset.smul_sum, hscale, smul_smul]; rw [Finset.sum_comm]
    have hterm : ∀ m ∈ carryDegSupport p,
        (∑ x : (ZMod p)ˣ,
          ((((x⁻¹ ^ ℓ : (ZMod p)ˣ) : ZMod p) * (x : ZMod p) ^ m) • homogCarryWord p m u v)) =
          if m = ℓ then -homogCarryWord p ℓ u v else 0 := fun m hm ↦ by
      simp_rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Finset.sum_smul,
        sum_units_inv_pow_mul_pow ℓ m]
      have hmod_iff := mod_eq_iff_of_mem_carryDegBoundSet hp hp_ge
        (carryDegSupport_subset_carryDegBoundSet hp hℓ)
        (carryDegSupport_subset_carryDegBoundSet hp hm)
      by_cases hmℓ : m = ℓ
      · subst hmℓ; simp
      · simp [hmℓ, show ℓ % (p - 1) ≠ m % (p - 1) from fun h ↦ hmℓ (hmod_iff.mp h).symm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ (fun _ ↦ -homogCarryWord p ℓ u v)]
    simp [hℓ]
  rwa [← hcomb_eq]

private lemma pow_mul_pow_mem_of_homog {p : ℕ} [Fact p.Prime] {ι : Type*}
    {V K : Submodule (ZMod p) (ι → ZMod p)} {ℓ : ℕ}
    (hhomog : ∀ u ∈ V, ∀ v ∈ V, homogCarryWord p ℓ u v ∈ K)
    {d₀ : Fin 2 →₀ ℕ} (hd₀ : d₀ ∈ (carryPoly p).support) (hd₀_sum : d₀ 0 + d₀ 1 = ℓ) :
    ∀ u ∈ V, ∀ v ∈ V, u ^ d₀ 0 * v ^ d₀ 1 ∈ K := by
  classical
  rcases bounds_of_mem_support_carryPoly hd₀ with ⟨hr1, hr2, _, _⟩
  have hc_ne : (carryPoly p).coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀
  intro u hu v hv
  have hcomb_mem : -(∑ y : (ZMod p)ˣ,
      (((y⁻¹ ^ d₀ 0 : (ZMod p)ˣ) : ZMod p)) • homogCarryWord p ℓ ((y : ZMod p) • u) v) ∈ K :=
    K.neg_mem (K.sum_mem fun y _ ↦ K.smul_mem _ (hhomog _ (V.smul_mem _ hu) v hv))
  have hscale_u : ∀ y : (ZMod p)ˣ, homogCarryWord p ℓ ((y : ZMod p) • u) v =
      ∑ d ∈ (carryPoly p).support with d 0 + d 1 = ℓ,
        ((y : ZMod p) ^ d 0 * (carryPoly p).coeff d) • (u ^ d 0 * v ^ d 1) := fun y ↦ by
    dsimp [homogCarryWord]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ext i; simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, mul_pow]; ring
  have hcomb_eq : -(∑ y : (ZMod p)ˣ,
      (((y⁻¹ ^ d₀ 0 : (ZMod p)ˣ) : ZMod p)) • homogCarryWord p ℓ ((y : ZMod p) • u) v) =
      (carryPoly p).coeff d₀ • (u ^ d₀ 0 * v ^ d₀ 1) := by
    simp_rw [hscale_u, Finset.smul_sum, smul_smul, ← mul_assoc]; rw [Finset.sum_comm]
    have hterm : ∀ d ∈ ({d ∈ (carryPoly p).support | d 0 + d 1 = ℓ} : Finset (Fin 2 →₀ ℕ)),
        (∑ y : (ZMod p)ˣ,
          ((((y⁻¹ ^ d₀ 0 : (ZMod p)ˣ) : ZMod p) * (y : ZMod p) ^ d 0 *
            (carryPoly p).coeff d) • (u ^ d 0 * v ^ d 1))) =
          if d = d₀ then -((carryPoly p).coeff d₀ • (u ^ d₀ 0 * v ^ d₀ 1)) else 0 := by
      intro d hd; rw [Finset.mem_filter] at hd
      rcases bounds_of_mem_support_carryPoly hd.1 with ⟨hd0_1, hd0_2, _, _⟩
      simp_rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_smul, ← Finset.sum_smul,
        sum_units_inv_pow_mul_pow (d₀ 0) (d 0)]
      by_cases hdd₀ : d = d₀
      · subst hdd₀; simp
      · have hmod_ne : d₀ 0 % (p - 1) ≠ d 0 % (p - 1) := fun hmod ↦ hdd₀ <| by
          have hr_eq : d₀ 0 = d 0 := by
            by_cases hr_top : d₀ 0 = p - 1 <;> by_cases hd_top : d 0 = p - 1
            · omega
            · rw [hr_top, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [hd_top, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
          ext idx
          fin_cases idx
          · exact hr_eq.symm
          · change d 1 = d₀ 1; omega
        simp [hdd₀, hmod_ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hc_ne, hd₀_sum]
  rw [hcomb_eq] at hcomb_mem
  have hinv := K.smul_mem ((carryPoly p).coeff d₀)⁻¹ hcomb_mem
  rwa [inv_smul_smul₀ hc_ne] at hinv

/-- Multilinear carry extraction: for any prime `p`, index set `ι`, and $\mathbb{F}_p$-subspaces
`V K : Submodule (ZMod p) (ι → ZMod p)`, coordinatewise closure `(fun i ↦ evalCarryPoly p (u i)
(v i)) ∈ K` for `u, v ∈ V` holds if and only if every `ℓ`-fold Hadamard product of vectors in `V`
with `ℓ ∈ carryDegSupport p` lies in `K`. -/
theorem forall_evalCarryPoly_mem_iff_forall_prod_mem (p : ℕ) [Fact p.Prime] {ι : Type*}
    (V K : Submodule (ZMod p) (ι → ZMod p)) :
    (∀ u ∈ V, ∀ v ∈ V, (fun i ↦ evalCarryPoly p (u i) (v i)) ∈ K) ↔
      ∀ ℓ ∈ carryDegSupport p, ∀ w : Fin ℓ → ι → ZMod p, (∀ t, w t ∈ V) → (∏ t, w t) ∈ K := by
  classical
  constructor
  · intro hVK ℓ hℓ w hw
    rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hp
    · rw [carryDegSupport_two, Finset.mem_singleton] at hℓ; subst hℓ
      have hprod2 : (∏ t : Fin 2, w t) = fun i ↦ evalCarryPoly 2 (w 0 i) (w 1 i) := by
        ext i; rw [Finset.prod_apply, Fin.prod_univ_two, evalCarryPoly_two_eq_mul]
      exact hprod2 ▸ hVK (w 0) (hw 0) (w 1) (hw 1)
    · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      rcases mem_carryDegSupport_iff.mp hℓ with ⟨d₀, hd₀, hd₀_sum⟩
      rcases bounds_of_mem_support_carryPoly hd₀ with ⟨hr1, hr2, hs1, hs2⟩
      set r := d₀ 0; set s := d₀ 1
      have hpow_mem := pow_mul_pow_mem_of_homog
        (fun u hu v hv ↦ homogCarryWord_mem_of_odd hp hVK hℓ hu hv) hd₀ hd₀_sum
      let x : Fin r → ι → ZMod p := fun a ↦ w ⟨a.1, by omega⟩
      let y : Fin s → ι → ZMod p := fun b ↦ w ⟨r + b.1, by omega⟩
      have hsplit_prod : (∏ t : Fin ℓ, w t) = (∏ a : Fin r, x a) * (∏ b : Fin s, y b) := by
        ext i; simp only [Finset.prod_apply, Pi.mul_apply, x, y]
        let e : Fin r ⊕ Fin s ≃ Fin ℓ := (finSumFinEquiv (m := r) (n := s)).trans (finCongr hd₀_sum)
        rw [← Equiv.prod_comp e (fun t ↦ w t i), Fintype.prod_sum_type]; rfl
      have hfac_ne : ∀ n < p, (n.factorial : ZMod p) ≠ 0 := fun n hn ↦ by
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Nat.factorial_succ, Nat.cast_mul]
          exact mul_ne_zero (natCast_ne_zero_of_pos_lt (by omega) hn) (ihm (by omega))
      have hfac_prod_ne := mul_ne_zero (hfac_ne r (by omega)) (hfac_ne s (by omega))
      have hscaled_mem : (((r.factorial : ZMod p) * (s.factorial : ZMod p)) •
          ∏ t : Fin ℓ, w t) ∈ K := by
        have hcast_eq : (((r.factorial : ZMod p) * (s.factorial : ZMod p)) • ∏ t : Fin ℓ, w t) =
            ((r.factorial : ι → ZMod p) * ∏ a : Fin r, x a) *
              ((s.factorial : ι → ZMod p) * ∏ b : Fin s, y b) := by
          rw [hsplit_prod]; ext i; simp [mul_assoc, mul_left_comm]
        rw [hcast_eq, factorial_mul_prod_eq_sum_pow r x, factorial_mul_prod_eq_sum_pow s y,
          Finset.sum_mul]
        refine K.sum_mem fun S₁ _ ↦ ?_
        rw [Finset.mul_sum]; refine K.sum_mem fun S₂ _ ↦ ?_
        rw [show ((-1 : ι → ZMod p) ^ (r - #S₁) * (∑ a ∈ S₁, x a) ^ r) *
            ((-1 : ι → ZMod p) ^ (s - #S₂) * (∑ b ∈ S₂, y b) ^ s) =
            ((-1 : ZMod p) ^ (r - #S₁) * (-1 : ZMod p) ^ (s - #S₂)) •
              ((∑ a ∈ S₁, x a) ^ r * (∑ b ∈ S₂, y b) ^ s) by
          ext i; simp [mul_assoc, mul_left_comm, mul_comm]]
        exact K.smul_mem _ (hpow_mem _ (V.sum_mem fun a _ ↦ hw _) _ (V.sum_mem fun b _ ↦ hw _))
      have hinv := K.smul_mem ((r.factorial : ZMod p) * (s.factorial : ZMod p))⁻¹ hscaled_mem
      rwa [inv_smul_smul₀ hfac_prod_ne] at hinv
  · intro hprod u hu v hv
    rw [evalCarryPoly_word_eq_sum]; refine K.sum_mem fun d hd ↦ K.smul_mem _ ?_
    have hprod_split : ∀ a b : ℕ,
        (∏ t : Fin (a + b), (if t.val < a then u else v)) = u ^ a * v ^ b := fun a b ↦ by
      induction b with
      | zero => simp
      | succ b ihb =>
        rw [Nat.add_succ, Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, show ¬ a + b < a by omega, ↓reduceIte,
          ihb, pow_succ, mul_assoc]
    exact hprod_split (d 0) (d 1) ▸
      hprod (d 0 + d 1) (mem_carryDegSupport_iff.mpr ⟨d, hd, rfl⟩)
        (fun t ↦ if t.val < d 0 then u else v) fun t ↦ by split_ifs <;> assumption

end MultilinearExtraction

/-! ### 4. Irregular-prime gap between $L^*(p)$ and $L(p)$ at $p = 37$ -/

section IrregularPrime37

private instance instFactPrime37 : Fact (Nat.Prime 37) := ⟨by decide⟩

/-- At $p = 37$, $5 = 1 + 2 \cdot 2$ lies in `carryDegBoundSet 37`. -/
theorem five_mem_carryDegBoundSet_37 : 5 ∈ carryDegBoundSet 37 :=
  mem_carryDegBoundSet_iff.mpr (Or.inl ⟨2, ⟨by decide, by decide⟩, rfl⟩)

private def innerSum37 (v : ℕ) : ℕ → ZMod 37
  | 0 => 0
  | a + 1 => innerSum37 v a + (-(((a + 1 : ℕ) : ZMod 37))) ^ v

private lemma sum_Icc_pow_eq_innerSum37 (v : ℕ) :
    ∀ a ≤ 36, (∑ b ∈ Finset.Icc (37 - a) (36 : ℕ), (b : ZMod 37) ^ v) = innerSum37 v a := by
  intro a ha; induction a with
  | zero => simp [innerSum37]
  | succ a iha =>
    have hIcc : Finset.Icc (37 - (a + 1)) (36 : ℕ) =
        insert (37 - (a + 1)) (Finset.Icc (37 - a) (36 : ℕ)) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcast : ((37 - (a + 1) : ℕ) : ZMod 37) = -((a + 1 : ℕ) : ZMod 37) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), iha (by omega), innerSum37,
      hcast, add_comm]

private lemma coeff_sum_37_eq_outer (r s : ℕ) :
    (∑ a ∈ Finset.Icc (1 : ℕ) 36, ∑ b ∈ Finset.Icc (37 - a) (36 : ℕ),
      (a : ZMod 37) ^ (36 - r) * (b : ZMod 37) ^ (36 - s)) =
      ∑ a ∈ Finset.Icc (1 : ℕ) 36, (a : ZMod 37) ^ (36 - r) * innerSum37 (36 - s) a :=
  Finset.sum_congr rfl fun a ha ↦ by
    rw [← Finset.mul_sum, sum_Icc_pow_eq_innerSum37 (36 - s) a (Finset.mem_Icc.mp ha).2]

/-- At the irregular prime $p = 37$ ($37 \mid B_{32}$), $5 \notin \mathrm{carryDegSupport}\, 37$. -/
theorem five_notMem_carryDegSupport_37 : 5 ∉ carryDegSupport 37 := by
  rw [mem_carryDegSupport_iff]; rintro ⟨d, hd, hsum⟩
  rcases bounds_of_mem_support_carryPoly hd with ⟨h0, h0', h1, h1'⟩
  have hne := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_carryPoly_of_bounds h0 h0' h1 h1'] at hne
  change (∑ a ∈ Finset.Icc (1 : ℕ) 36, ∑ b ∈ Finset.Icc (37 - a) (36 : ℕ),
    (a : ZMod 37) ^ (36 - d 0) * (b : ZMod 37) ^ (36 - d 1)) ≠ 0 at hne
  rw [coeff_sum_37_eq_outer] at hne
  have hcases : (d 0 = 1 ∧ d 1 = 4) ∨ (d 0 = 2 ∧ d 1 = 3) ∨
      (d 0 = 3 ∧ d 1 = 2) ∨ (d 0 = 4 ∧ d 1 = 1) := by omega
  rcases hcases with ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩ <;>
    · rw [hd0, hd1] at hne; exact hne (by decide)

/-- Strictness of the inclusion `carryDegSupport 37 ⊂ carryDegBoundSet 37` at $p = 37$. -/
theorem carryDegSupport_ssubset_carryDegBoundSet_37 :
    carryDegSupport 37 ⊂ carryDegBoundSet 37 := by
  rw [Finset.ssubset_iff_of_subset (carryDegSupport_subset_carryDegBoundSet (by decide))]
  exact ⟨5, five_mem_carryDegBoundSet_37, five_notMem_carryDegSupport_37⟩

/-- Counterexample showing `carryDegSupport` cannot be replaced by `carryDegBoundSet` in
`forall_evalCarryPoly_mem_iff_forall_prod_mem` at $p = 37$. -/
theorem exists_subspace_counterexample_carryDegBoundSet_37 :
    ∃ V K : Submodule (ZMod 37) (Fin 36 → ZMod 37),
      (∀ u ∈ V, ∀ v ∈ V, (fun i ↦ evalCarryPoly 37 (u i) (v i)) ∈ K) ∧
      ∃ w : Fin 5 → Fin 36 → ZMod 37, (∀ t, w t ∈ V) ∧ (∏ t, w t) ∉ K := by
  have hodd : Odd 37 := by decide
  have hpow_ne : ∀ m ∈ (carryDegBoundSet 37).erase 5,
      (2 : ZMod 37) ^ m ≠ (2 : ZMod 37) ^ 5 := by decide
  have h2_ne : (2 : ZMod 37) ≠ 0 := by decide
  have h2_36 : (2 : ZMod 37) ^ 36 = 1 := by decide
  let g : Fin 36 → ZMod 37 := fun m ↦ (2 : ZMod 37) ^ m.val
  let V : Submodule (ZMod 37) (Fin 36 → ZMod 37) := Submodule.span (ZMod 37) {g}
  let φ : (Fin 36 → ZMod 37) →ₗ[ZMod 37] ZMod 37 :=
    { toFun := fun z ↦ ∑ m : Fin 36, z m * ((2 : ZMod 37)⁻¹ ^ 5) ^ m.val
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  let K : Submodule (ZMod 37) (Fin 36 → ZMod 37) := LinearMap.ker φ
  refine ⟨V, K, (forall_evalCarryPoly_mem_iff_forall_prod_mem 37 V K).mpr fun ℓ hℓ w hw ↦ ?_,
    ⟨fun _ ↦ g, fun _ ↦ Submodule.subset_span (Set.mem_singleton g), ?_⟩⟩
  · have hℓ_mem : ℓ ∈ (carryDegBoundSet 37).erase 5 :=
      Finset.mem_erase.mpr ⟨fun h5 ↦ five_notMem_carryDegSupport_37 (h5 ▸ hℓ),
        carryDegSupport_subset_carryDegBoundSet hodd hℓ⟩
    set ζ : ZMod 37 := (2 : ZMod 37) ^ ℓ * (2 : ZMod 37)⁻¹ ^ 5
    have hζ_ne_one : ζ ≠ 1 := fun h1 ↦ hpow_ne ℓ hℓ_mem <| by
      calc (2 : ZMod 37) ^ ℓ = ζ * (2 : ZMod 37) ^ 5 := by
            dsimp [ζ]; rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ h2_ne, one_pow, mul_one]
        _ = (2 : ZMod 37) ^ 5 := by rw [h1, one_mul]
    have hζ36 : ζ ^ 36 = 1 := by
      dsimp [ζ]; rw [mul_pow, pow_right_comm, h2_36, one_pow, one_mul,
        pow_right_comm ((2 : ZMod 37)⁻¹) 5 36, inv_pow, h2_36, inv_one, one_pow]
    have hg_pow_mem : g ^ ℓ ∈ K := by
      rw [LinearMap.mem_ker]
      have hsum_eq : φ (g ^ ℓ) = ∑ m ∈ Finset.range 36, ζ ^ m := by
        dsimp [φ]; rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun m _ ↦ by dsimp [g, ζ]; rw [pow_right_comm, ← mul_pow]
      have hgeom := geom_sum_mul ζ 36
      rw [hζ36, sub_self] at hgeom
      exact hsum_eq ▸ (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne_one)
    choose α hα using fun t ↦ Submodule.mem_span_singleton.mp (hw t)
    have hw_prod : (∏ t : Fin ℓ, w t) = (∏ t : Fin ℓ, α t) • (g ^ ℓ) := by
      ext m; simp only [Finset.prod_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
      have hterm : ∀ t : Fin ℓ, w t m = α t * g m := fun t ↦ by
        rw [← hα t, Pi.smul_apply, smul_eq_mul]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    exact hw_prod ▸ K.smul_mem _ hg_pow_mem
  · rw [LinearMap.mem_ker, show (∏ _ : Fin 5, g) = g ^ 5 by simp]
    dsimp [φ]
    have hterm : ∀ m ∈ (Finset.univ : Finset (Fin 36)),
        g m ^ 5 * ((2 : ZMod 37)⁻¹ ^ 5) ^ m.val = 1 := fun m _ ↦ by
      dsimp [g]; rw [pow_right_comm, ← mul_pow, ← mul_pow, mul_inv_cancel₀ h2_ne, one_pow, one_pow]
    rw [Finset.sum_congr rfl hterm]
    exact (by decide : (∑ _ : Fin 36, (1 : ZMod 37)) ≠ 0)

end IrregularPrime37
end ModularCyclic
