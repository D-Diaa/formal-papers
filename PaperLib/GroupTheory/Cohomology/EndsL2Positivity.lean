module

public import PaperLib.GroupTheory.Cohomology.FirstL2Betti
public import PaperLib.GroupTheory.Ends.NestedCut

import Mathlib.GroupTheory.FreeGroup.Reduce
import PaperLib.GroupTheory.Geometric.EndsFreeSubgroup

/-!
# Positivity of the First $L^2$-Betti Number and Multi-Ended Finite-Index Rigidity

This module combines Kesten's spectral gap for groups containing a non-abelian free subgroup with
the proper-cut $1$-cocycle construction of Bekka and Valette to prove under standard Lean axioms
that every group $G$ with at least three ends ($3 \le e(G, \{1\})$) has strictly positive first
$L^2$-Betti number $\beta_1^{(2)}(G) > 0$, and is therefore finite-index rigid.

## Main definitions

* `PaperLib.GroupTheory.Cohomology.cutCocycle`: the $1$-cocycle
  $c_B(g)(x) = \mathbf{1}_{g B}(x) - \mathbf{1}_B(x) \in \ell^2(G, \mathbb{R})$ attached to an
  almost-invariant cut $A \subseteq G$ via $B := A^{-1}$.

## Main results

* `PaperLib.GroupTheory.Cohomology.spectralGap_freeGroupFinTwo`: Kesten's spectral gap
  $\|f\|_2^2 \le 4 (\|\lambda_{x_0} f - f\|_2^2 + \|\lambda_{x_1} f - f\|_2^2)$ on
  $\ell^2(F_2, \mathbb{R})$.
* `PaperLib.GroupTheory.Cohomology.spectralGap_of_freeGroupFinTwo_injective`: lifting the spectral
  gap to any group admitting an injective homomorphism $F_2 \hookrightarrow G$.
* `PaperLib.GroupTheory.Cohomology.spectralGap_of_gen`: spectral gap with respect to any finite
  generating family of a group containing $F_2$.
* `PaperLib.GroupTheory.Cohomology.isOneCocycle_cutCocycle`: $c_B$ is a $1$-cocycle.
* `PaperLib.GroupTheory.Cohomology.firstL2Betti_pos_of_spectralGap_and_cut`: positivity of
  $\beta_1^{(2)}(G)$ from a proper almost-invariant cut and a spectral gap.
* `PaperLib.GroupTheory.Cohomology.firstL2Betti_pos_of_three_le_pairEndCount`: every finitely
  generated group with $3 \le e(G, \{1\})$ satisfies $\beta_1^{(2)}(G) > 0$.
* `PaperLib.GroupTheory.Cohomology.isFiniteIndexRigid_of_fg_three_le_pairEndCount`: every group
  with $3 \le e(G, \{1\})$ is finite-index rigid.

## References

* M. E. B. Bekka and A. Valette, *Group cohomology, functional analysis and Kazhdan's property
  (T)*, J. Funct. Anal. 149 (1997), 273–296.
* H. Kesten, *Full Banach mean values on countable groups*, Math. Scand. 7 (1959), 146–156.
* M. Sykiotis, *Finite index rigidity of hyperbolic groups*, Israel J. Math. 226 (2018),
  395–408.
-/

public section

open scoped Pointwise Topology

universe u v

namespace PaperLib.GroupTheory.Cohomology

/-! ### 1. Basic $\ell^2$ and Left-Regular Helpers -/

private lemma summable_sq_l2 {α : Type u} (f : lp (fun _ : α ↦ ℝ) 2) :
    Summable (fun x : α ↦ (f x) ^ 2) := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := (memℓp_gen_iff hpos).mp f.2
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private lemma norm_sq_l2_eq_tsum {α : Type u} (f : lp (fun _ : α ↦ ℝ) 2) :
    ‖f‖ ^ 2 = ∑' x : α, (f x) ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hpos f
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private lemma hasSum_sq_l2 {α : Type u} (f : lp (fun _ : α ↦ ℝ) 2) :
    HasSum (fun x : α ↦ (f x) ^ 2) (‖f‖ ^ 2) := by
  rw [norm_sq_l2_eq_tsum]
  exact (summable_sq_l2 f).hasSum

private lemma finset_sum_sq_le_norm_sq {α : Type u} (f : lp (fun _ : α ↦ ℝ) 2) (F : Finset α) :
    ∑ x ∈ F, (f x) ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [norm_sq_l2_eq_tsum]
  exact (summable_sq_l2 f).sum_le_tsum F (fun _ _ ↦ sq_nonneg _)

private lemma norm_leftReg_inv_sub {G : Type u} [Group G] (g : G)
    (f : lp (fun _ : G ↦ ℝ) 2) :
    ‖leftReg g⁻¹ f - f‖ = ‖leftReg g f - f‖ := by
  calc ‖leftReg g⁻¹ f - f‖
      = ‖leftReg g (leftReg g⁻¹ f - f)‖ := ((leftReg g).norm_map _).symm
    _ = ‖leftReg g (leftReg g⁻¹ f) - leftReg g f‖ := by rw [map_sub]
    _ = ‖f - leftReg g f‖ := by
        rw [← leftReg_mul, mul_inv_cancel, leftReg_one]
        rfl
    _ = ‖leftReg g f - f‖ := norm_sub_rev _ _

private lemma norm_leftReg_mul_sub_le {G : Type u} [Group G] (g₁ g₂ : G)
    (f : lp (fun _ : G ↦ ℝ) 2) :
    ‖leftReg (g₁ * g₂) f - f‖ ≤ ‖leftReg g₁ f - f‖ + ‖leftReg g₂ f - f‖ := by
  have heq : leftReg (g₁ * g₂) f - f =
      leftReg g₁ (leftReg g₂ f - f) + (leftReg g₁ f - f) := by
    rw [leftReg_mul, map_sub]
    abel
  rw [heq]
  calc ‖leftReg g₁ (leftReg g₂ f - f) + (leftReg g₁ f - f)‖
      ≤ ‖leftReg g₁ (leftReg g₂ f - f)‖ + ‖leftReg g₁ f - f‖ := norm_add_le _ _
    _ = ‖leftReg g₂ f - f‖ + ‖leftReg g₁ f - f‖ := by rw [(leftReg g₁).norm_map]
    _ = ‖leftReg g₁ f - f‖ + ‖leftReg g₂ f - f‖ := add_comm _ _

/-! ### 2. Kesten Spectral Gap on $F_2$ and Overgroups -/

private def letterVal (c : Fin 2 × Bool) : FreeGroup (Fin 2) :=
  FreeGroup.mk [c]

private lemma letterVal_eq_of (i : Fin 2) :
    letterVal (i, true) = FreeGroup.of i := rfl

private lemma letterVal_eq_inv_of (i : Fin 2) :
    letterVal (i, false) = (FreeGroup.of i)⁻¹ := rfl

private def childrenFinset (v : FreeGroup (Fin 2)) : Finset (Fin 2 × Bool) :=
  match v.toWord with
  | [] => Finset.univ
  | d :: _ => Finset.univ.erase (d.1, !d.2)

private lemma three_le_card_childrenFinset (v : FreeGroup (Fin 2)) :
    3 ≤ (childrenFinset v).card := by
  dsimp only [childrenFinset]
  cases v.toWord with
  | nil =>
    dsimp only
    have hcard : (Finset.univ : Finset (Fin 2 × Bool)).card = 4 := by decide
    omega
  | cons d rest =>
    dsimp only
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    have hcard : (Finset.univ : Finset (Fin 2 × Bool)).card = 4 := by decide
    omega

private lemma isReduced_cons_of_mem_childrenFinset {v : FreeGroup (Fin 2)}
    {c : Fin 2 × Bool} (hc : c ∈ childrenFinset v) :
    FreeGroup.IsReduced (c :: v.toWord) := by
  have hred := FreeGroup.isReduced_toWord (x := v)
  dsimp only [childrenFinset] at hc
  cases h : v.toWord with
  | nil => exact List.isChain_singleton c
  | cons d rest =>
    rw [h] at hc hred
    have hne : c ≠ (d.1, !d.2) := (Finset.mem_erase.mp hc).1
    refine List.IsChain.cons_cons (fun heq ↦ ?_) hred
    by_contra hbool
    apply hne
    refine Prod.ext heq ?_
    cases hc2 : c.2 <;> cases hd2 : d.2 <;> simp_all

private lemma toWord_letterVal_mul {v : FreeGroup (Fin 2)} {c : Fin 2 × Bool}
    (hc : c ∈ childrenFinset v) :
    (letterVal c * v).toWord = c :: v.toWord := by
  have hmul : letterVal c * v = FreeGroup.mk (c :: v.toWord) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := v)]
    rfl
  rw [hmul, FreeGroup.toWord_mk]
  exact FreeGroup.isReduced_iff_reduce_eq.mp (isReduced_cons_of_mem_childrenFinset hc)

/-- Kesten's spectral gap on the free group $F_2 = \langle x_0, x_1 \rangle$: for every
$f \in \ell^2(F_2, \mathbb{R})$,
$\|f\|_2^2 \le 4 (\|\lambda_{x_0} f - f\|_2^2 + \|\lambda_{x_1} f - f\|_2^2)$. -/
theorem spectralGap_freeGroupFinTwo (f : lp (fun _ : FreeGroup (Fin 2) ↦ ℝ) 2) :
    ‖f‖ ^ 2 ≤
      4 * (‖leftReg (FreeGroup.of 0) f - f‖ ^ 2 + ‖leftReg (FreeGroup.of 1) f - f‖ ^ 2) := by
  have hsum_U : ∑ c : Fin 2 × Bool, ‖leftReg (letterVal c) f - f‖ ^ 2 =
      2 * (‖leftReg (FreeGroup.of 0) f - f‖ ^ 2 + ‖leftReg (FreeGroup.of 1) f - f‖ ^ 2) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fintype.sum_bool, letterVal_eq_of, letterVal_eq_inv_of, norm_leftReg_inv_sub]
    ring
  have hfin : ∀ F : Finset (FreeGroup (Fin 2)),
      3 * ∑ v ∈ F, (f v) ^ 2 ≤
        2 * ‖f‖ ^ 2 +
          4 * (‖leftReg (FreeGroup.of 0) f - f‖ ^ 2 + ‖leftReg (FreeGroup.of 1) f - f‖ ^ 2) := by
    intro F
    let P : Finset (Σ _ : FreeGroup (Fin 2), Fin 2 × Bool) := F.sigma childrenFinset
    let ψ : (Σ _ : FreeGroup (Fin 2), Fin 2 × Bool) → FreeGroup (Fin 2) :=
      fun p ↦ letterVal p.2 * p.1
    have hψ_inj : Set.InjOn ψ (P : Set (Σ _ : FreeGroup (Fin 2), Fin 2 × Bool)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hc₁ : p₁.2 ∈ childrenFinset p₁.1 := (Finset.mem_sigma.mp hp₁).2
      have hc₂ : p₂.2 ∈ childrenFinset p₂.1 := (Finset.mem_sigma.mp hp₂).2
      have hw := congrArg FreeGroup.toWord heq
      dsimp only [ψ] at hw
      rw [toWord_letterVal_mul hc₁, toWord_letterVal_mul hc₂, List.cons.injEq] at hw
      have hv : p₁.1 = p₂.1 := by
        rw [← FreeGroup.mk_toWord (x := p₁.1), ← FreeGroup.mk_toWord (x := p₂.1), hw.2]
      cases p₁; cases p₂
      dsimp only at hv hw
      subst hv
      exact congrArg (Sigma.mk _) hw.1
    have h1 : 3 * ∑ v ∈ F, (f v) ^ 2 ≤ ∑ p ∈ P, (f p.1) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_sigma]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (3 : ℝ) ≤ ((childrenFinset v).card : ℝ) := by
        exact_mod_cast three_le_card_childrenFinset v
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have h2 : ∑ p ∈ P, (f p.1) ^ 2 ≤
        2 * ∑ p ∈ P, (f (ψ p)) ^ 2 +
          2 * ∑ p ∈ P, ((leftReg (letterVal p.2) f - f) (ψ p)) ^ 2 := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hdiff : f p.1 = f (ψ p) + (leftReg (letterVal p.2) f - f) (ψ p) := by
        change f p.1 = f (ψ p) + (leftReg (letterVal p.2) f (ψ p) - f (ψ p))
        rw [leftReg_apply]
        dsimp only [ψ]
        rw [inv_mul_cancel_left]
        ring
      rw [hdiff]
      nlinarith [sq_nonneg (f (ψ p) - (leftReg (letterVal p.2) f - f) (ψ p))]
    have h3 : ∑ p ∈ P, (f (ψ p)) ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun w ↦ (f w) ^ 2) hψ_inj]
      exact finset_sum_sq_le_norm_sq f (P.image ψ)
    have h4 : ∑ p ∈ P, ((leftReg (letterVal p.2) f - f) (ψ p)) ^ 2 ≤
        ∑ c : Fin 2 × Bool, ‖leftReg (letterVal c) f - f‖ ^ 2 := by
      rw [← Finset.sum_fiberwise (s := P) (g := fun p ↦ p.2)
        (f := fun p ↦ ((leftReg (letterVal p.2) f - f) (ψ p)) ^ 2)]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have heq_c : ∑ p ∈ P.filter (fun p ↦ p.2 = c),
            ((leftReg (letterVal p.2) f - f) (ψ p)) ^ 2 =
          ∑ p ∈ P.filter (fun p ↦ p.2 = c),
            ((leftReg (letterVal c) f - f) (ψ p)) ^ 2 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2]
      rw [heq_c]
      have hinj_c : Set.InjOn ψ
          ((P.filter (fun p ↦ p.2 = c) : Finset _) : Set _) :=
        hψ_inj.mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)
      rw [← Finset.sum_image (f := fun w ↦ ((leftReg (letterVal c) f - f) w) ^ 2) hinj_c]
      exact finset_sum_sq_le_norm_sq (leftReg (letterVal c) f - f) _
    linarith [h1, h2, h3, h4, hsum_U]
  have hlim : 3 * ‖f‖ ^ 2 ≤
      2 * ‖f‖ ^ 2 +
        4 * (‖leftReg (FreeGroup.of 0) f - f‖ ^ 2 + ‖leftReg (FreeGroup.of 1) f - f‖ ^ 2) :=
    le_of_tendsto ((hasSum_sq_l2 f).mul_left 3)
      (Filter.Eventually.of_forall fun F ↦ by rw [← Finset.mul_sum]; exact hfin F)
  linarith

private lemma sum_tsum_coset_le_norm_sq {G : Type u} [Group G] {Q : Type u}
    (φ : FreeGroup (Fin 2) →* G) (t : Q → G)
    (hψ_inj : Function.Injective (fun p : Q × FreeGroup (Fin 2) ↦ φ p.2 * t p.1))
    (h : lp (fun _ : G ↦ ℝ) 2) (Q₀ : Finset Q) :
    ∑ q ∈ Q₀, ∑' u : FreeGroup (Fin 2), (h (φ u * t q)) ^ 2 ≤ ‖h‖ ^ 2 := by
  classical
  have hsum_q : ∀ q : Q, Summable (fun u : FreeGroup (Fin 2) ↦ (h (φ u * t q)) ^ 2) := fun q ↦ by
    refine (summable_sq_l2 h).comp_injective fun u₁ u₂ heq ↦ ?_
    exact congrArg Prod.snd (hψ_inj (a₁ := (q, u₁)) (a₂ := (q, u₂)) heq)
  rw [← Summable.tsum_finsetSum fun q _ ↦ hsum_q q]
  have hhasSum : HasSum (fun u : FreeGroup (Fin 2) ↦ ∑ q ∈ Q₀, (h (φ u * t q)) ^ 2)
      (∑' u : FreeGroup (Fin 2), ∑ q ∈ Q₀, (h (φ u * t q)) ^ 2) :=
    (summable_sum fun q _ ↦ hsum_q q).hasSum
  refine le_of_tendsto hhasSum (Filter.Eventually.of_forall fun U ↦ ?_)
  have hprod : ∑ u ∈ U, ∑ q ∈ Q₀, (h (φ u * t q)) ^ 2 =
      ∑ p ∈ Q₀ ×ˢ U, (h (φ p.2 * t p.1)) ^ 2 := by
    rw [Finset.sum_product, Finset.sum_comm]
  rw [hprod, ← Finset.sum_image (f := fun g ↦ (h g) ^ 2)
    (fun p₁ _ p₂ _ heq ↦ hψ_inj heq)]
  exact finset_sum_sq_le_norm_sq h _

/-- Lifting Kesten's spectral gap along any injective homomorphism
$\varphi : F_2 \hookrightarrow G$: for every $f \in \ell^2(G, \mathbb{R})$,
$\|f\|_2^2 \le 4 (\|\lambda_{\varphi(x_0)} f - f\|_2^2 + \|\lambda_{\varphi(x_1)} f - f\|_2^2)$.
-/
theorem spectralGap_of_freeGroupFinTwo_injective {G : Type u} [Group G]
    (φ : FreeGroup (Fin 2) →* G) (hφ : Function.Injective φ)
    (f : lp (fun _ : G ↦ ℝ) 2) :
    ‖f‖ ^ 2 ≤
      4 * (‖leftReg (φ (FreeGroup.of 0)) f - f‖ ^ 2 +
        ‖leftReg (φ (FreeGroup.of 1)) f - f‖ ^ 2) := by
  classical
  let s : Setoid G :=
    { r := fun x y ↦ ∃ u : FreeGroup (Fin 2), φ u * x = y
      iseqv :=
        { refl := fun x ↦ ⟨1, by simp⟩
          symm := fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [← hu, ← mul_assoc, ← map_mul, inv_mul_cancel,
            map_one, one_mul]⟩
          trans := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨v * u, by rw [map_mul, mul_assoc, hu, hv]⟩ } }
  let Q := Quotient s
  let t : Q → G := Quotient.out
  have hrep : ∀ g : G, ∃ u : FreeGroup (Fin 2), φ u * t (Quotient.mk s g) = g := fun g ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk s g))
  have hψ_inj : Function.Injective (fun p : Q × FreeGroup (Fin 2) ↦ φ p.2 * t p.1) := by
    rintro ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ heq
    dsimp only at heq
    have hrel : s.r (t q₁) (t q₂) :=
      ⟨u₂⁻¹ * u₁, by
        rw [map_mul, map_inv, mul_assoc, heq, inv_mul_cancel_left]⟩
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound hrel
    subst hq
    have hu : u₁ = u₂ := hφ (mul_right_cancel heq)
    subst hu
    rfl
  let restrict : Q → lp (fun _ : FreeGroup (Fin 2) ↦ ℝ) 2 := fun q ↦
    ⟨fun u ↦ f (φ u * t q), by
      change Memℓp (fun u : FreeGroup (Fin 2) ↦ f (φ u * t q)) 2
      have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      rw [memℓp_gen_iff hpos]
      have hinj : Function.Injective (fun u : FreeGroup (Fin 2) ↦ φ u * t q) := fun u₁ u₂ heq ↦
        congrArg Prod.snd (hψ_inj (a₁ := (q, u₁)) (a₂ := (q, u₂)) heq)
      exact ((memℓp_gen_iff hpos).mp f.2).comp_injective hinj⟩
  have hrestrict_diff : ∀ (w : FreeGroup (Fin 2)) (q : Q) (u : FreeGroup (Fin 2)),
      (leftReg w (restrict q) - restrict q) u =
        (leftReg (φ w) f - f) (φ u * t q) := fun w q u ↦ by
    change leftReg w (restrict q) u - restrict q u =
      leftReg (φ w) f (φ u * t q) - f (φ u * t q)
    rw [leftReg_apply, leftReg_apply]
    change f (φ (w⁻¹ * u) * t q) - f (φ u * t q) = f ((φ w)⁻¹ * (φ u * t q)) - f (φ u * t q)
    rw [map_mul, map_inv, mul_assoc]
  have hfin : ∀ K : Finset G,
      ∑ g ∈ K, (f g) ^ 2 ≤
        4 * (‖leftReg (φ (FreeGroup.of 0)) f - f‖ ^ 2 +
          ‖leftReg (φ (FreeGroup.of 1)) f - f‖ ^ 2) := by
    intro K
    let Q₀ : Finset Q := K.image (Quotient.mk s)
    have hK_le : ∑ g ∈ K, (f g) ^ 2 ≤ ∑ q ∈ Q₀, ‖restrict q‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := Quotient.mk s) (t := Q₀) (fun g hg ↦ Finset.mem_image_of_mem _ hg)]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      let Kq := K.filter (fun g ↦ Quotient.mk s g = q)
      let uOf : G → FreeGroup (Fin 2) := fun g ↦ (hrep g).choose
      have huOf : ∀ g ∈ Kq, φ (uOf g) * t q = g := fun g hg ↦ by
        have hq_eq : Quotient.mk s g = q := (Finset.mem_filter.mp hg).2
        rw [← hq_eq]
        exact (hrep g).choose_spec
      have huOf_inj : Set.InjOn uOf (Kq : Set G) := by
        intro g₁ hg₁ g₂ hg₂ heq
        rw [← huOf g₁ hg₁, ← huOf g₂ hg₂, heq]
      have hsum_eq : ∑ g ∈ Kq, (f g) ^ 2 =
          ∑ g ∈ Kq, (restrict q (uOf g)) ^ 2 := by
        refine Finset.sum_congr rfl fun g hg ↦ ?_
        change (f g) ^ 2 = (f (φ (uOf g) * t q)) ^ 2
        rw [huOf g hg]
      rw [hsum_eq, ← Finset.sum_image (f := fun u ↦ (restrict q u) ^ 2) huOf_inj]
      exact finset_sum_sq_le_norm_sq (restrict q) _
    have hgap_sum : ∑ q ∈ Q₀, ‖restrict q‖ ^ 2 ≤
        4 * (∑ q ∈ Q₀, ‖leftReg (FreeGroup.of 0) (restrict q) - restrict q‖ ^ 2 +
          ∑ q ∈ Q₀, ‖leftReg (FreeGroup.of 1) (restrict q) - restrict q‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ ↦ spectralGap_freeGroupFinTwo (restrict q)
    have h0 : ∑ q ∈ Q₀, ‖leftReg (FreeGroup.of 0) (restrict q) - restrict q‖ ^ 2 ≤
        ‖leftReg (φ (FreeGroup.of 0)) f - f‖ ^ 2 := by
      have heq : ∑ q ∈ Q₀, ‖leftReg (FreeGroup.of 0) (restrict q) - restrict q‖ ^ 2 =
          ∑ q ∈ Q₀, ∑' u : FreeGroup (Fin 2),
            ((leftReg (φ (FreeGroup.of 0)) f - f) (φ u * t q)) ^ 2 := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [norm_sq_l2_eq_tsum]
        exact tsum_congr fun u ↦ by rw [hrestrict_diff]
      rw [heq]
      exact sum_tsum_coset_le_norm_sq φ t hψ_inj _ Q₀
    have h1 : ∑ q ∈ Q₀, ‖leftReg (FreeGroup.of 1) (restrict q) - restrict q‖ ^ 2 ≤
        ‖leftReg (φ (FreeGroup.of 1)) f - f‖ ^ 2 := by
      have heq : ∑ q ∈ Q₀, ‖leftReg (FreeGroup.of 1) (restrict q) - restrict q‖ ^ 2 =
          ∑ q ∈ Q₀, ∑' u : FreeGroup (Fin 2),
            ((leftReg (φ (FreeGroup.of 1)) f - f) (φ u * t q)) ^ 2 := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [norm_sq_l2_eq_tsum]
        exact tsum_congr fun u ↦ by rw [hrestrict_diff]
      rw [heq]
      exact sum_tsum_coset_le_norm_sq φ t hψ_inj _ Q₀
    linarith [hK_le, hgap_sum, h0, h1]
  exact le_of_tendsto (hasSum_sq_l2 f) (Filter.Eventually.of_forall hfin)

/-- Spectral gap with respect to any finite generating family `s : I → G` of a group admitting
an injective homomorphism $\varphi : F_2 \hookrightarrow G$. -/
theorem spectralGap_of_gen {G : Type u} [Group G] {I : Type v} [Fintype I]
    (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (φ : FreeGroup (Fin 2) →* G) (hφ : Function.Injective φ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ f : lp (fun _ : G ↦ ℝ) 2, ε * ‖f‖ ^ 2 ≤ ∑ i : I, ‖leftReg (s i) f - f‖ ^ 2 := by
  have hbound : ∀ g : G, ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : lp (fun _ : G ↦ ℝ) 2,
        ‖leftReg g f - f‖ ≤ C * Real.sqrt (∑ i : I, ‖leftReg (s i) f - f‖ ^ 2) := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range s) := hs.symm ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction
      (p := fun g _ ↦ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : lp (fun _ : G ↦ ℝ) 2,
        ‖leftReg g f - f‖ ≤ C * Real.sqrt (∑ i : I, ‖leftReg (s i) f - f‖ ^ 2))
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩
      refine ⟨1, zero_le_one, fun f ↦ ?_⟩
      rw [one_mul]
      have hle : ‖leftReg (s i) f - f‖ ^ 2 ≤ ∑ j : I, ‖leftReg (s j) f - f‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : I ↦ ‖leftReg (s j) f - f‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact (Real.le_sqrt_of_sq_le hle)
    · refine ⟨0, le_rfl, fun f ↦ ?_⟩
      rw [leftReg_one, zero_mul]
      change ‖f - f‖ ≤ 0
      simp
    · rintro g₁ g₂ _ _ ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun f ↦ ?_⟩
      calc ‖leftReg (g₁ * g₂) f - f‖
          ≤ ‖leftReg g₁ f - f‖ + ‖leftReg g₂ f - f‖ := norm_leftReg_mul_sub_le g₁ g₂ f
        _ ≤ C₁ * Real.sqrt (∑ i : I, ‖leftReg (s i) f - f‖ ^ 2) +
              C₂ * Real.sqrt (∑ i : I, ‖leftReg (s i) f - f‖ ^ 2) := add_le_add (h₁ f) (h₂ f)
        _ = (C₁ + C₂) * Real.sqrt (∑ i : I, ‖leftReg (s i) f - f‖ ^ 2) := (add_mul _ _ _).symm
    · rintro g _ ⟨C, hC, h⟩
      refine ⟨C, hC, fun f ↦ ?_⟩
      rw [norm_leftReg_inv_sub]
      exact h f
  obtain ⟨C₀, _, h0⟩ := hbound (φ (FreeGroup.of 0))
  obtain ⟨C₁, _, h1⟩ := hbound (φ (FreeGroup.of 1))
  let D : ℝ := 4 * (C₀ ^ 2 + C₁ ^ 2) + 1
  have hD_pos : 0 < D := by positivity
  refine ⟨D⁻¹, inv_pos.mpr hD_pos, fun f ↦ ?_⟩
  set Ssum : ℝ := ∑ i : I, ‖leftReg (s i) f - f‖ ^ 2
  have hSsum_nn : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq0 : ‖leftReg (φ (FreeGroup.of 0)) f - f‖ ^ 2 ≤ C₀ ^ 2 * Ssum := by
    have hle := h0 f
    have hsq : ‖leftReg (φ (FreeGroup.of 0)) f - f‖ ^ 2 ≤ (C₀ * Real.sqrt Ssum) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [mul_pow, Real.sq_sqrt hSsum_nn] at hsq
  have hsq1 : ‖leftReg (φ (FreeGroup.of 1)) f - f‖ ^ 2 ≤ C₁ ^ 2 * Ssum := by
    have hle := h1 f
    have hsq : ‖leftReg (φ (FreeGroup.of 1)) f - f‖ ^ 2 ≤ (C₁ * Real.sqrt Ssum) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [mul_pow, Real.sq_sqrt hSsum_nn] at hsq
  have hgap := spectralGap_of_freeGroupFinTwo_injective φ hφ f
  have hmul : ‖f‖ ^ 2 ≤ D * Ssum := by
    dsimp only [D]
    nlinarith [hgap, hsq0, hsq1, hSsum_nn]
  rw [inv_mul_le_iff₀ hD_pos]
  exact hmul

/-! ### 3. Cut Cocycle and Positivity of $\beta_1^{(2)}$ -/

private lemma finite_symmDiff_smul_inv {G : Type u} [Group G] {S A : Set G}
    (hS_gen : Subgroup.closure S = ⊤) (hA : Group.IsAlmostInvariant S A) (g : G) :
    (symmDiff (g • A⁻¹) A⁻¹).Finite := by
  have hg : g ∈ Subgroup.closure S := hS_gen.symm ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction
    (p := fun g _ ↦ (symmDiff (g • A⁻¹) A⁻¹).Finite) ?_ ?_ ?_ ?_ hg
  · intro u hu
    have hsub : symmDiff (u • A⁻¹) A⁻¹ ⊆
        (fun p : G × G ↦ p.1⁻¹) '' Group.cutBoundary S A := by
      intro x hx
      refine ⟨(x⁻¹, u), ?_, inv_inv x⟩
      rw [Group.mem_cutBoundary_iff]
      refine ⟨hu, ?_⟩
      simp only [Set.mem_symmDiff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul,
        Set.mem_inv, mul_inv_rev, inv_inv] at hx
      tauto
    exact (((Group.isAlmostInvariant_iff S A).mp hA).image _).subset hsub
  · simp
  · intro g₁ g₂ _ _ h₁ h₂
    have hsub : symmDiff ((g₁ * g₂) • A⁻¹) A⁻¹ ⊆
        ((g₁ * ·) '' symmDiff (g₂ • A⁻¹) A⁻¹) ∪ symmDiff (g₁ • A⁻¹) A⁻¹ := by
      intro x hx
      by_cases hmem : x ∈ symmDiff (g₁ • A⁻¹) A⁻¹
      · exact Or.inr hmem
      · refine Or.inl ⟨g₁⁻¹ * x, ?_, mul_inv_cancel_left g₁ x⟩
        simp only [Set.mem_symmDiff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul,
          mul_inv_rev, mul_assoc] at hx hmem ⊢
        tauto
    exact ((h₂.image _).union h₁).subset hsub
  · intro g _ h
    have hsub : symmDiff (g⁻¹ • A⁻¹) A⁻¹ ⊆ (g⁻¹ * ·) '' symmDiff (g • A⁻¹) A⁻¹ := by
      intro x hx
      refine ⟨g * x, ?_, inv_mul_cancel_left g x⟩
      simp only [Set.mem_symmDiff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul,
        inv_inv, inv_mul_cancel_left] at hx ⊢
      tauto
    exact (h.image _).subset hsub

private lemma memℓp_cutCocycleFun {G : Type u} [Group G] {S A : Set G}
    (hS_gen : Subgroup.closure S = ⊤) (hA : Group.IsAlmostInvariant S A) (g : G) :
    Memℓp (fun x : G ↦
      Set.indicator (g • A⁻¹) (fun _ ↦ (1 : ℝ)) x - Set.indicator A⁻¹ (fun _ ↦ (1 : ℝ)) x) 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hpos]
  have hfin := finite_symmDiff_smul_inv hS_gen hA g
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx ↦ ?_
  have hx' : x ∉ symmDiff (g • A⁻¹) A⁻¹ := fun h ↦ hx (hfin.mem_toFinset.mpr h)
  have hiff : x ∈ g • A⁻¹ ↔ x ∈ A⁻¹ := by
    simp only [Set.mem_symmDiff] at hx'
    tauto
  by_cases hmem : x ∈ A⁻¹
  · have hmem' : x ∈ g • A⁻¹ := hiff.mpr hmem
    simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
  · have hmem' : x ∉ g • A⁻¹ := fun h ↦ hmem (hiff.mp h)
    simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']

/-- The $1$-cocycle $c_B(g)(x) = \mathbf{1}_{g B}(x) - \mathbf{1}_B(x) \in \ell^2(G, \mathbb{R})$
attached to an almost-invariant cut $A \subseteq G$ (with $B := A^{-1}$) relative to a generating
set $S \subseteq G$. -/
noncomputable def cutCocycle {G : Type u} [Group G] {S A : Set G}
    (hS_gen : Subgroup.closure S = ⊤) (hA : Group.IsAlmostInvariant S A) (g : G) :
    lp (fun _ : G ↦ ℝ) 2 :=
  ⟨fun x ↦ Set.indicator (g • A⁻¹) (fun _ ↦ (1 : ℝ)) x - Set.indicator A⁻¹ (fun _ ↦ (1 : ℝ)) x,
    memℓp_cutCocycleFun hS_gen hA g⟩

/-- Pointwise evaluation of `cutCocycle`. -/
theorem cutCocycle_apply {G : Type u} [Group G] {S A : Set G}
    (hS_gen : Subgroup.closure S = ⊤) (hA : Group.IsAlmostInvariant S A) (g x : G) :
    cutCocycle hS_gen hA g x =
      Set.indicator (g • A⁻¹) (fun _ ↦ (1 : ℝ)) x -
        Set.indicator A⁻¹ (fun _ ↦ (1 : ℝ)) x := by rfl

private lemma indicator_smul_eq {G : Type u} [Group G] (g : G) (B : Set G) (x : G) :
    Set.indicator B (fun _ ↦ (1 : ℝ)) (g⁻¹ * x) =
      Set.indicator (g • B) (fun _ ↦ (1 : ℝ)) x := by
  by_cases h : x ∈ g • B
  · have h' : g⁻¹ * x ∈ B := (Set.mem_smul_set_iff_inv_smul_mem).mp h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
  · have h' : g⁻¹ * x ∉ B := fun hm ↦ h ((Set.mem_smul_set_iff_inv_smul_mem).mpr hm)
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]

/-- `cutCocycle` is a $1$-cocycle for the left regular representation on $\ell^2(G, \mathbb{R})$. -/
theorem isOneCocycle_cutCocycle {G : Type u} [Group G] {S A : Set G}
    (hS_gen : Subgroup.closure S = ⊤) (hA : Group.IsAlmostInvariant S A) :
    IsOneCocycle (cutCocycle hS_gen hA) := by
  rw [isOneCocycle_iff]
  intro g₁ g₂
  ext x
  change cutCocycle hS_gen hA (g₁ * g₂) x =
    cutCocycle hS_gen hA g₁ x + leftReg g₁ (cutCocycle hS_gen hA g₂) x
  rw [leftReg_apply, cutCocycle_apply, cutCocycle_apply, cutCocycle_apply,
    indicator_smul_eq, indicator_smul_eq, smul_smul]
  ring

private lemma not_infinite_of_memℓp_ge {G : Type u} (f : lp (fun _ : G ↦ ℝ) 2) {X : Set G}
    {c : ℝ} (hc : 0 < c) (hX : ∀ x ∈ X, c ≤ |f x|) : ¬ X.Infinite := by
  intro hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (‖f‖ ^ 2 / c ^ 2)
  obtain ⟨F, hFX, hFcard⟩ := hinf.exists_subset_card_eq N
  have hsum : (N : ℝ) * c ^ 2 ≤ ∑ x ∈ F, (f x) ^ 2 := by
    rw [← hFcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hle : c ≤ |f x| := hX x (hFX hx)
    have hsq : c ^ 2 ≤ |f x| ^ 2 := pow_le_pow_left₀ (le_of_lt hc) hle 2
    rwa [sq_abs] at hsq
  have hle_norm : (N : ℝ) * c ^ 2 ≤ ‖f‖ ^ 2 := hsum.trans (finset_sum_sq_le_norm_sq f F)
  have hlt : ‖f‖ ^ 2 < (N : ℝ) * c ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hN
  linarith

/-- If a finitely generated group $G$ admits a proper $S$-almost-invariant cut for a generating
set $S$ and has a spectral gap relative to a finite generating family $s : I \to G$, then
$\beta_1^{(2)}(G) > 0$. -/
theorem firstL2Betti_pos_of_spectralGap_and_cut {G : Type u} [Group G] [Group.FG G]
    {I : Type v} [Fintype I] {S A : Set G}
    (hS_gen : Subgroup.closure S = ⊤) (hA : Group.IsProperAlmostInvariant S A)
    (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ f : lp (fun _ : G ↦ ℝ) 2,
      ε * ‖f‖ ^ 2 ≤ ∑ i : I, ‖leftReg (s i) f - f‖ ^ 2) :
    0 < firstL2Betti G := by
  rw [firstL2Betti_pos_iff s hs]
  let c := cutCocycle hS_gen ((Group.isProperAlmostInvariant_iff S A).mp hA).1
  refine ⟨c, isOneCocycle_cutCocycle hS_gen _, fun hmem ↦ ?_⟩
  let v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) := WithLp.toLp 2 (fun i ↦ c (s i))
  have hmem' : v ∈ closure (coboundarySubmodule s : Set _) := hmem
  obtain ⟨w, hw_mem, hw_tendsto⟩ := mem_closure_iff_seq_limit.mp hmem'
  have hex_f : ∀ n : ℕ, ∃ f : lp (fun _ : G ↦ ℝ) 2, coboundaryMap s f = w n := fun n ↦
    (mem_coboundarySubmodule s (w n)).mp (hw_mem n)
  let f : ℕ → lp (fun _ : G ↦ ℝ) 2 := fun n ↦ (hex_f n).choose
  have hf_eq : ∀ n : ℕ, coboundaryMap s (f n) = w n := fun n ↦ (hex_f n).choose_spec
  have hcb_norm : ∀ h : lp (fun _ : G ↦ ℝ) 2,
      ε * ‖h‖ ^ 2 ≤ ‖coboundaryMap s h‖ ^ 2 := fun h ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [coboundaryMap_apply] using hgap h
  have hf_cauchy : CauchySeq f := by
    have hw_cauchy : CauchySeq w := hw_tendsto.cauchySeq
    rw [Metric.cauchySeq_iff] at hw_cauchy ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hw_cauchy (Real.sqrt ε * δ) (mul_pos (Real.sqrt_pos.mpr hε) hδ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist_w : dist (w m) (w n) < Real.sqrt ε * δ := hN m hm n hn
    rw [dist_eq_norm] at hdist_w ⊢
    have hsub : coboundaryMap s (f m - f n) = w m - w n := by
      rw [map_sub, hf_eq m, hf_eq n]
    have hle : ε * ‖f m - f n‖ ^ 2 ≤ ‖w m - w n‖ ^ 2 := by
      rw [← hsub]
      exact hcb_norm (f m - f n)
    have hlt_sq : ‖w m - w n‖ ^ 2 < (Real.sqrt ε * δ) ^ 2 :=
      pow_lt_pow_left₀ hdist_w (norm_nonneg _) (by decide)
    rw [mul_pow, Real.sq_sqrt (le_of_lt hε)] at hlt_sq
    have hsq_lt : ‖f m - f n‖ ^ 2 < δ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (f m - f n)]
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hf_cauchy
  have hcb_tendsto : Filter.Tendsto w Filter.atTop (𝓝 (coboundaryMap s f₀)) := by
    have h := ((coboundaryMap s).continuous.tendsto f₀).comp hf₀
    simpa only [Function.comp_def, hf_eq] using h
  have hcb_eq : coboundaryMap s f₀ = v := tendsto_nhds_unique hcb_tendsto hw_tendsto
  let hfun : G → ℝ := fun x ↦ Set.indicator A⁻¹ (fun _ ↦ (1 : ℝ)) x - f₀ x
  have hhfun_gen : ∀ i : I, ∀ x : G, hfun ((s i)⁻¹ * x) = hfun x := fun i x ↦ by
    have hi : leftReg (s i) f₀ - f₀ = c (s i) := by
      have := congrArg (fun u : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) ↦ u.ofLp i) hcb_eq
      simpa only [coboundaryMap_apply, v] using this
    have hix := congrArg (fun u : lp (fun _ : G ↦ ℝ) 2 ↦ u x) hi
    change leftReg (s i) f₀ x - f₀ x = c (s i) x at hix
    rw [leftReg_apply] at hix
    have hcix : c (s i) x =
        Set.indicator (s i • A⁻¹) (fun _ ↦ (1 : ℝ)) x - Set.indicator A⁻¹ (fun _ ↦ (1 : ℝ)) x :=
      cutCocycle_apply hS_gen _ (s i) x
    dsimp only [hfun]
    rw [indicator_smul_eq]
    linarith
  have hhfun_all : ∀ g : G, ∀ x : G, hfun (g⁻¹ * x) = hfun x := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range s) := hs.symm ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction
      (p := fun g _ ↦ ∀ x : G, hfun (g⁻¹ * x) = hfun x) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩
      exact hhfun_gen i
    · intro x; simp
    · intro g₁ g₂ _ _ h₁ h₂ x
      rw [mul_inv_rev, mul_assoc, h₂, h₁]
    · intro g _ h x
      rw [inv_inv]
      have hx := h (g * x)
      rw [inv_mul_cancel_left] at hx
      exact hx.symm
  let κ : ℝ := hfun 1
  have hf₀_eq : ∀ x : G, f₀ x = Set.indicator A⁻¹ (fun _ ↦ (1 : ℝ)) x - κ := fun x ↦ by
    have hx := hhfun_all x x
    rw [inv_mul_cancel] at hx
    dsimp only [κ, hfun] at hx ⊢
    linarith
  have hcut : Group.IsProperCut A := ((Group.isProperAlmostInvariant_iff S A).mp hA).2
  have hA_inf : A.Infinite := ((Group.isProperCut_iff A).mp hcut).1
  have hAc_inf : Aᶜ.Infinite := ((Group.isProperCut_iff A).mp hcut).2
  have hB_inf : A⁻¹.Infinite := by
    have heq : A⁻¹ = (Equiv.inv G) '' A := by
      ext x
      simp [Set.mem_inv]
    rw [heq]
    exact hA_inf.image (Equiv.inv G).injective.injOn
  have hBc_inf : (A⁻¹)ᶜ.Infinite := by
    have heq : (A⁻¹)ᶜ = (Equiv.inv G) '' Aᶜ := by
      ext x
      simp [Set.mem_inv]
    rw [heq]
    exact hAc_inf.image (Equiv.inv G).injective.injOn
  by_cases hκ : κ = 0
  · refine not_infinite_of_memℓp_ge f₀ (X := A⁻¹) one_pos (fun x hx ↦ ?_) hB_inf
    rw [hf₀_eq x, Set.indicator_of_mem hx, hκ, sub_zero, abs_one]
  · refine not_infinite_of_memℓp_ge f₀ (X := (A⁻¹)ᶜ) (abs_pos.mpr hκ) (fun x hx ↦ ?_) hBc_inf
    rw [hf₀_eq x, Set.indicator_of_notMem hx, zero_sub, abs_neg]

/-! ### 4. Main Theorems for Multi-Ended Groups -/

/-- Every finitely generated group with at least three ends ($3 \le e(G, \{1\})$) has strictly
positive first $L^2$-Betti number $\beta_1^{(2)}(G) > 0$. -/
theorem firstL2Betti_pos_of_three_le_pairEndCount {G : Type u} [Group G] [Group.FG G]
    (hend : 3 ≤ Group.pairEndCount G ⊥) :
    0 < firstL2Betti G := by
  obtain ⟨hfg, hcut, φ, hφ⟩ :=
    PaperLib.GroupTheory.Geometric.exists_properCut_and_freeGroupFinTwo_of_three_le_pairEndCount
      hend
  obtain ⟨S₀, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp hfg
  let S : Set G := (S₀ ∪ S₀⁻¹) ∪ {1}
  have hS_fin : S.Finite := (hS₀_fin.union hS₀_fin.inv).union (Set.finite_singleton 1)
  have hS_one : (1 : G) ∈ S := Or.inr rfl
  have hS_symm : S⁻¹ = S := by
    ext x
    simp only [S, Set.mem_inv, Set.mem_union, Set.mem_singleton_iff, inv_inv, inv_eq_one]
    tauto
  have hS_gen : Subgroup.closure S = ⊤ :=
    eq_top_iff.mpr
      (hS₀_gen ▸ Subgroup.closure_mono
        (Set.subset_union_of_subset_left Set.subset_union_left _))
  have hS : Group.IsFiniteSymmGenSet S := ⟨hS_fin, hS_one, hS_symm, hS_gen⟩
  obtain ⟨A, hA⟩ := hcut hS
  let s : hS_fin.toFinset → G := Subtype.val
  have hs_gen : Subgroup.closure (Set.range s) = ⊤ := by
    have hrange : Set.range s = S := by
      ext x
      simp [s, hS_fin.mem_toFinset]
    rw [hrange]
    exact hS_gen
  obtain ⟨ε, hε, hgap⟩ := spectralGap_of_gen s hs_gen φ hφ
  exact firstL2Betti_pos_of_spectralGap_and_cut hS_gen hA s hs_gen hε hgap

/-- Every group with at least three ends ($3 \le e(G, \{1\})$) is finite-index rigid. -/
theorem isFiniteIndexRigid_of_fg_three_le_pairEndCount {G : Type u} [Group G]
    (hend : 3 ≤ Group.pairEndCount G ⊥) :
    Group.IsFiniteIndexRigid G := by
  have : Group.FG G :=
    (PaperLib.GroupTheory.Geometric.exists_properCut_and_freeGroupFinTwo_of_three_le_pairEndCount
      hend).1
  exact isFiniteIndexRigid_of_firstL2Betti_pos G
    (firstL2Betti_pos_of_three_le_pairEndCount hend)

end PaperLib.GroupTheory.Cohomology

end
