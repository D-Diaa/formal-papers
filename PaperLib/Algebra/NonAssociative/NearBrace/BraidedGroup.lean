module

public import PaperLib.Algebra.NonAssociative.NearBrace.Basic
public import PaperLib.Algebra.YangBaxter.SetTheoretic

import Mathlib.GroupTheory.Perm.Fin

/-!
# $p$-Braidings, $p$-Deformed Braided Groups, and Multi-Parametric Near-Brace Solutions

This module formalizes $p$-braidings and $p$-deformed braided groups following Doikou--Rybołowicz,
shows that every $p$-braiding on a group $G$ yields a non-degenerate set-theoretic solution of the
braid (Yang--Baxter) equation, constructs the multi-parametric near-brace maps
$\sigma^p_a(b) = a \cdot b \cdot z_1 - a \cdot \xi + z_2$ and
$\tau^p_b(a) = (\sigma^p_a(b))^{-1} \cdot a \cdot b$ together with their explicit inverse
$(\hat{\sigma}^p_x(y), \hat{\tau}^p_y(x))$, and proves that they furnish $p$-braidings and
bijective non-degenerate set-theoretic Yang--Baxter solutions.

## Main definitions

- `PaperLib.YangBaxter.IsPBraiding`: $p$-braiding predicate on a group $G$ defining a $p$-deformed
  braided group.
- `PaperLib.NearBrace.sigmaP`, `PaperLib.NearBrace.tauP`, `PaperLib.NearBrace.pBraidMap`:
  multi-parametric near-brace component maps and associated braid map.
- `PaperLib.NearBrace.sigmaPHat`, `PaperLib.NearBrace.tauPHat`, `PaperLib.NearBrace.pBraidMapInv`:
  explicit inverse component maps and inverse candidate braid map.

## Main results

- `PaperLib.YangBaxter.IsPBraiding.isNondegenerateYBESolution`: every $p$-braiding on a group $G$
  is a non-degenerate set-theoretic solution of the Yang--Baxter equation.
- `PaperLib.YangBaxter.isPBraiding_swap_of_commGroup`,
  `PaperLib.YangBaxter.exists_nontrivial_isPBraiding`,
  `PaperLib.YangBaxter.exists_nontrivial_not_isPBraiding`: commutative twist $p$-braiding and
  nontrivial positive and negative separation witnesses.
- `PaperLib.NearBrace.bijective_sigmaP`, `PaperLib.NearBrace.bijective_tauP`,
  `PaperLib.NearBrace.sigmaP_mul_tauP`, `PaperLib.NearBrace.sigmaP_sigmaP`,
  `PaperLib.NearBrace.sigmaP_mul_sigmaP_tauP`: unconditional bijectivity of each component family
  and composition/interaction identities.
- `PaperLib.NearBrace.isRightDistribAt_of_mul_mul_sub_eq`,
  `PaperLib.NearBrace.isRightDistribAt_of_neg_mul_add_mul_mul_eq`: derivation of right
  distributivity of $\xi$ from right distributivity of $z_1, z_2$ and constant-difference laws.
- `PaperLib.NearBrace.inv_eq_iff_component_eqs`, `PaperLib.NearBrace.pBraidMapInv_leftInverse`,
  `PaperLib.NearBrace.pBraidMapInv_rightInverse`, `PaperLib.NearBrace.bijective_pBraidMap`:
  componentwise inversion criterion and explicit two-sided inverse of the multi-parametric braid
  map.
- `PaperLib.NearBrace.isPBraiding_pBraidMap`,
  `PaperLib.NearBrace.isNondegenerateYBESolution_pBraidMap`,
  `PaperLib.NearBrace.isYBESolution_pBraidMap`: multi-parametric $p$-braiding and non-degenerate
  Yang--Baxter solution theorems for near braces.
- `PaperLib.NearBrace.exists_nontrivial_nearBrace_pBraidMap_ne_swap`,
  `PaperLib.NearBrace.zmod4LeftBrace_pBraidMap_ne_swap`: nontrivial non-swap witnesses on near
  braces and on `ZMod4LeftBrace`.

## References

- A. Doikou and B. Rybołowicz, *Near braces and $p$-deformed braided groups*,
  Bull. Lond. Math. Soc. 56 (2024), no. 1, 124–139.
- J.-H. Lu, M. Yan, and Y.-C. Zhu, *On the set-theoretical Yang--Baxter equation*,
  Duke Math. J. 104 (2000), no. 1, 1–18.
- W. Rump, *Braces, radical rings, and the quantum Yang--Baxter equation*,
  J. Algebra 307 (2007), no. 1, 153–170.
- L. Guarnieri and L. Vendramin, *Skew braces and the Yang--Baxter equation*,
  Math. Comp. 86 (2017), no. 307, 2519–2534.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag (1995).
- J. D. P. Meldrum, *Near-Rings and Their Links with Groups*, Pitman (1985).
-/

public section

namespace PaperLib

section PBraidingDefs

namespace YangBaxter

open _root_.YangBaxter

/-- A bijective, left-right non-degenerate map $r : G \times G \to G \times G$ on a group $G$
is a **$p$-braiding** (making $G$ a **$p$-deformed braided group**) if it preserves multiplication
$x \cdot y = (r(x, y))_1 \cdot (r(x, y))_2$ and there exist families of bijections
$f_x, g_x : G \to G$ satisfying the deformed braided-group laws
$(\mathrm{id} \times m)(r_{12}(r_{23}(x, y, w))) = (f_{x \cdot y}(w), f_{x \cdot y}(w)^{-1} x y w)$
and
$(m \times \mathrm{id})(r_{23}(r_{12}(x, y, w))) = (g_x(y \cdot w), g_x(y \cdot w)^{-1} x y w)$. -/
@[expose]
def IsPBraiding {G : Type*} [Group G] (r : G × G → G × G) : Prop :=
  Function.Bijective r ∧ IsLeftRightNondegenerate r ∧
    (∀ x y : G, x * y = (r (x, y)).1 * (r (x, y)).2) ∧
    ∃ f g : G → G → G,
      (∀ x, Function.Bijective (f x)) ∧
      (∀ x, Function.Bijective (g x)) ∧
      (∀ x y w : G,
        (let p := map12 r (map23 r (x, y, w)); (p.1, p.2.1 * p.2.2)) =
          (f (x * y) w, (f (x * y) w)⁻¹ * x * y * w)) ∧
      (∀ x y w : G,
        (let p := map23 r (map12 r (x, y, w)); (p.1 * p.2.1, p.2.2)) =
          (g x (y * w), (g x (y * w))⁻¹ * x * y * w))

/-- Definitional equality for `YangBaxter.IsPBraiding`. -/
theorem isPBraiding_def {G : Type*} [Group G] (r : G × G → G × G) :
    IsPBraiding r =
      (Function.Bijective r ∧ IsLeftRightNondegenerate r ∧
        (∀ x y : G, x * y = (r (x, y)).1 * (r (x, y)).2) ∧
        ∃ f g : G → G → G,
          (∀ x, Function.Bijective (f x)) ∧
          (∀ x, Function.Bijective (g x)) ∧
          (∀ x y w : G,
            (let p := map12 r (map23 r (x, y, w)); (p.1, p.2.1 * p.2.2)) =
              (f (x * y) w, (f (x * y) w)⁻¹ * x * y * w)) ∧
          (∀ x y w : G,
            (let p := map23 r (map12 r (x, y, w)); (p.1 * p.2.1, p.2.2)) =
              (g x (y * w), (g x (y * w))⁻¹ * x * y * w))) := by
  rfl

/-- Pointwise characterization of `YangBaxter.IsPBraiding`. -/
@[grind =]
theorem isPBraiding_iff {G : Type*} [Group G] (r : G × G → G × G) :
    IsPBraiding r ↔
      Function.Bijective r ∧ IsLeftRightNondegenerate r ∧
        (∀ x y : G, x * y = (r (x, y)).1 * (r (x, y)).2) ∧
        ∃ f g : G → G → G,
          (∀ x, Function.Bijective (f x)) ∧
          (∀ x, Function.Bijective (g x)) ∧
          (∀ x y w : G,
            (let p := map12 r (map23 r (x, y, w)); (p.1, p.2.1 * p.2.2)) =
              (f (x * y) w, (f (x * y) w)⁻¹ * x * y * w)) ∧
          (∀ x y w : G,
            (let p := map23 r (map12 r (x, y, w)); (p.1 * p.2.1, p.2.2)) =
              (g x (y * w), (g x (y * w))⁻¹ * x * y * w)) := by
  exact Iff.rfl

private theorem mul_map12 {G : Type*} [Group G] {r : G × G → G × G}
    (hmul : ∀ x y : G, x * y = (r (x, y)).1 * (r (x, y)).2) (a b c : G) :
    (map12 r (a, b, c)).1 * (map12 r (a, b, c)).2.1 * (map12 r (a, b, c)).2.2 = a * b * c := by
  simp only [map12_apply, ← hmul]

private theorem mul_map23 {G : Type*} [Group G] {r : G × G → G × G}
    (hmul : ∀ x y : G, x * y = (r (x, y)).1 * (r (x, y)).2) (a b c : G) :
    (map23 r (a, b, c)).1 * (map23 r (a, b, c)).2.1 * (map23 r (a, b, c)).2.2 = a * b * c := by
  simp only [map23_apply, mul_assoc, ← hmul]

/-- Every $p$-braiding on a group $G$ is a non-degenerate set-theoretic solution of the
Yang--Baxter (braid) equation. -/
theorem IsPBraiding.isNondegenerateYBESolution {G : Type*} [Group G]
    {r : G × G → G × G} (h : IsPBraiding r) : IsNondegenerateYBESolution r := by
  rcases h with ⟨_, hnd, hmul, f, g, _, _, hf, hg⟩
  refine (isNondegenerateYBESolution_iff_and r).mpr ⟨(isYBESolution_iff_forall r).mpr ?_, hnd⟩
  intro x y w
  have h1L : (map12 r (map23 r (map12 r (x, y, w)))).1 = f (x * y) w := by
    have hfp := congrArg Prod.fst (hf (r (x, y)).1 (r (x, y)).2 w)
    dsimp only at hfp
    rw [← hmul x y] at hfp
    simpa only [map12_apply] using hfp
  have h1R : (map23 r (map12 r (map23 r (x, y, w)))).1 = f (x * y) w := by
    have hfp := congrArg Prod.fst (hf x y w)
    dsimp only at hfp
    rw [map23_def]
    exact hfp
  have h1 : (map12 r (map23 r (map12 r (x, y, w)))).1 =
      (map23 r (map12 r (map23 r (x, y, w)))).1 :=
    h1L.trans h1R.symm
  have h3L : (map12 r (map23 r (map12 r (x, y, w)))).2.2 = (g x (y * w))⁻¹ * x * y * w := by
    have hgp := congrArg Prod.snd (hg x y w)
    dsimp only at hgp
    rw [map12_def]
    exact hgp
  have h3R : (map23 r (map12 r (map23 r (x, y, w)))).2.2 = (g x (y * w))⁻¹ * x * y * w := by
    have hgp := congrArg Prod.snd (hg x (r (y, w)).1 (r (y, w)).2)
    dsimp only at hgp
    rw [← hmul y w, mul_assoc ((g x (y * w))⁻¹ * x) (r (y, w)).1 (r (y, w)).2, ← hmul y w,
      ← mul_assoc] at hgp
    simpa only [map23_apply] using hgp
  have h3 : (map12 r (map23 r (map12 r (x, y, w)))).2.2 =
      (map23 r (map12 r (map23 r (x, y, w)))).2.2 :=
    h3L.trans h3R.symm
  have hprodL :
      (map12 r (map23 r (map12 r (x, y, w)))).1 *
        (map12 r (map23 r (map12 r (x, y, w)))).2.1 *
        (map12 r (map23 r (map12 r (x, y, w)))).2.2 = x * y * w := by
    let p1 := map12 r (x, y, w)
    let p2 := map23 r (p1.1, p1.2.1, p1.2.2)
    change (map12 r (p2.1, p2.2.1, p2.2.2)).1 * (map12 r (p2.1, p2.2.1, p2.2.2)).2.1 *
        (map12 r (p2.1, p2.2.1, p2.2.2)).2.2 = x * y * w
    rw [mul_map12 hmul, mul_map23 hmul, mul_map12 hmul]
  have hprodR :
      (map23 r (map12 r (map23 r (x, y, w)))).1 *
        (map23 r (map12 r (map23 r (x, y, w)))).2.1 *
        (map23 r (map12 r (map23 r (x, y, w)))).2.2 = x * y * w := by
    let q1 := map23 r (x, y, w)
    let q2 := map12 r (q1.1, q1.2.1, q1.2.2)
    change (map23 r (q2.1, q2.2.1, q2.2.2)).1 * (map23 r (q2.1, q2.2.1, q2.2.2)).2.1 *
        (map23 r (q2.1, q2.2.1, q2.2.2)).2.2 = x * y * w
    rw [mul_map23 hmul, mul_map12 hmul, mul_map23 hmul]
  have h2 : (map12 r (map23 r (map12 r (x, y, w)))).2.1 =
      (map23 r (map12 r (map23 r (x, y, w)))).2.1 := by
    have hprod := hprodL.trans hprodR.symm
    rw [h1, h3] at hprod
    exact mul_left_cancel (mul_right_cancel hprod)
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- On any commutative group $G$, the coordinate twist map `Prod.swap` is a $p$-braiding with
$f_x(w) = w$ and $g_x(w) = w$. -/
theorem isPBraiding_swap_of_commGroup {G : Type*} [CommGroup G] :
    IsPBraiding (Prod.swap : G × G → G × G) := by
  refine ⟨Prod.swap_bijective,
    (isLeftRightNondegenerate_iff _).mpr ⟨fun _ ↦ Function.bijective_id,
      fun _ ↦ Function.bijective_id⟩,
    fun x y ↦ mul_comm x y,
    fun _ w ↦ w, fun _ w ↦ w,
    fun _ ↦ Function.bijective_id, fun _ ↦ Function.bijective_id,
    fun x y w ↦ ?_, fun x y w ↦ ?_⟩
  · simp only [map23_apply, Prod.fst_swap, Prod.snd_swap, map12_apply, Prod.mk.injEq,
      true_and]
    rw [mul_assoc w⁻¹ x y, mul_assoc w⁻¹ (x * y) w, mul_comm (x * y) w, inv_mul_cancel_left]
  · simp only [map12_apply, Prod.fst_swap, Prod.snd_swap, map23_apply, Prod.mk.injEq,
      true_and]
    rw [mul_assoc ((y * w)⁻¹ * x) y w, mul_assoc (y * w)⁻¹ x (y * w), mul_comm x (y * w),
      ← mul_assoc, inv_mul_cancel, one_mul]

/-- Positive witness for `YangBaxter.IsPBraiding` on a nontrivial group. -/
theorem exists_nontrivial_isPBraiding :
    ∃ (G : Type) (inst : Group G) (r : G × G → G × G), Nontrivial G ∧ @IsPBraiding G inst r :=
  ⟨Multiplicative (ZMod 2), inferInstance, Prod.swap, inferInstance, isPBraiding_swap_of_commGroup⟩

/-- Negative witness for `YangBaxter.IsPBraiding` on a nontrivial non-abelian group
(`Equiv.Perm (Fin 3)` with `Prod.swap`, which fails $x \cdot y = y \cdot x$). -/
theorem exists_nontrivial_not_isPBraiding :
    ∃ (G : Type) (inst : Group G) (r : G × G → G × G),
      Nontrivial G ∧ ¬ @IsPBraiding G inst r := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, Prod.swap, inferInstance, fun h ↦ ?_⟩
  have hmul := h.2.2.1 (Equiv.swap 0 1) (Equiv.swap 1 2)
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hmul
  revert h0
  decide

end YangBaxter

end PBraidingDefs

section MultiParametricNearBrace

namespace NearBrace

section MapsAndIdentities

variable {B : Type*} [AddGroup B] [Group B]

/-- Multi-parametric left map $\sigma^p_a(b) = a \cdot b \cdot z_1 - a \cdot \xi + z_2$ on a near
brace $B$. -/
def sigmaP (z₁ z₂ ξ a b : B) : B :=
  a * b * z₁ - a * ξ + z₂

/-- Definitional equality for `NearBrace.sigmaP`. -/
theorem sigmaP_def (z₁ z₂ ξ a : B) :
    sigmaP z₁ z₂ ξ a = fun b ↦ a * b * z₁ - a * ξ + z₂ := by rfl

@[grind =]
theorem sigmaP_apply (z₁ z₂ ξ a b : B) :
    sigmaP z₁ z₂ ξ a b = a * b * z₁ - a * ξ + z₂ := by rfl

/-- For any near brace $B$ and any $z_1, z_2, \xi, a \in B$, the map $b \mapsto \sigma^p_a(b)$ is
bijective on $B$. -/
theorem bijective_sigmaP (z₁ z₂ ξ a : B) :
    Function.Bijective (sigmaP z₁ z₂ ξ a) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun u ↦ a⁻¹ * (u - z₂ + a * ξ) * z₁⁻¹, fun b ↦ ?_, fun u ↦ ?_⟩
  · dsimp only
    rw [sigmaP_apply, add_sub_cancel_right, sub_add_cancel, mul_assoc a b z₁,
      inv_mul_cancel_left, mul_inv_cancel_right]
  · dsimp only
    simp only [sigmaP_apply, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left,
      sub_add_cancel, add_sub_cancel_right]

/-- Multi-parametric right map $\tau^p_b(a) = (\sigma^p_a(b))^{-1} \cdot a \cdot b$ on a near
brace $B$. -/
def tauP (z₁ z₂ ξ b a : B) : B :=
  (sigmaP z₁ z₂ ξ a b)⁻¹ * a * b

/-- Definitional equality for `NearBrace.tauP`. -/
theorem tauP_def (z₁ z₂ ξ b : B) :
    tauP z₁ z₂ ξ b = fun a ↦ (sigmaP z₁ z₂ ξ a b)⁻¹ * a * b := by rfl

@[grind =]
theorem tauP_apply (z₁ z₂ ξ b a : B) :
    tauP z₁ z₂ ξ b a = (sigmaP z₁ z₂ ξ a b)⁻¹ * a * b := by rfl

/-- Fundamental factorization $\sigma^p_a(b) \cdot \tau^p_b(a) = a \cdot b$ in any near brace
$B$. -/
theorem sigmaP_mul_tauP (z₁ z₂ ξ a b : B) :
    sigmaP z₁ z₂ ξ a b * tauP z₁ z₂ ξ b a = a * b := by
  rw [tauP_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

private theorem tauP_eq_iff [NearBrace B] (z₁ z₂ ξ b a u : B) :
    tauP z₁ z₂ ξ b a = u ↔ a = z₂ * (ξ - b * z₁ + b * u⁻¹)⁻¹ := by
  have hadd :
      a * b * u⁻¹ = (a * b * z₁ - a * ξ) + z₂ ↔
        -(a * b * z₁ - a * ξ) + a * b * u⁻¹ = z₂ :=
    ⟨fun h ↦ by rw [h, neg_add_cancel_left], fun h ↦ by rw [← h, add_neg_cancel_left]⟩
  rw [tauP_apply, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul, sigmaP_apply,
    hadd, neg_sub, sub_eq_add_neg (a * ξ), ← sub_eq_add_neg (a * ξ) (a * b * z₁),
    mul_assoc a b z₁, mul_assoc a b u⁻¹, ← mul_sub_add a ξ (b * z₁) (b * u⁻¹),
    ← eq_mul_inv_iff_mul_eq]

/-- For any near brace $B$ and any $z_1, z_2, \xi, b \in B$, the map $a \mapsto \tau^p_b(a)$ is
bijective on $B$. -/
theorem bijective_tauP [NearBrace B] (z₁ z₂ ξ b : B) :
    Function.Bijective (tauP z₁ z₂ ξ b) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun u ↦ z₂ * (ξ - b * z₁ + b * u⁻¹)⁻¹, fun a ↦ ?_, fun u ↦ ?_⟩
  · exact ((tauP_eq_iff z₁ z₂ ξ b a (tauP z₁ z₂ ξ b a)).mp rfl).symm
  · exact (tauP_eq_iff z₁ z₂ ξ b (z₂ * (ξ - b * z₁ + b * u⁻¹)⁻¹) u).mpr rfl

/-- Composition identity for $\sigma^p$: if $z_1$ is right distributive and
$a \cdot z_2 \cdot z_1 - a \cdot \xi = c_1$ for all $a \in B$, then
$\sigma^p_a(\sigma^p_b(c)) =
a \cdot b \cdot c \cdot z_1 \cdot z_1 - a \cdot b \cdot \xi \cdot z_1 + c_1 + z_2$. -/
theorem sigmaP_sigmaP [NearBrace B] {z₁ z₂ ξ c₁ : B} (hz₁ : IsRightDistribAt B z₁)
    (hc₁ : ∀ a : B, a * z₂ * z₁ - a * ξ = c₁) (a b c : B) :
    sigmaP z₁ z₂ ξ a (sigmaP z₁ z₂ ξ b c) =
      a * b * c * z₁ * z₁ - a * b * ξ * z₁ + c₁ + z₂ := by
  have hz₁' := (isRightDistribAt_iff_mul_sub_add z₁).mp hz₁
  calc
    sigmaP z₁ z₂ ξ a (sigmaP z₁ z₂ ξ b c)
      = a * (b * c * z₁ - b * ξ + z₂) * z₁ - a * ξ + z₂ := rfl
    _ = (a * (b * c * z₁) - a * (b * ξ) + a * z₂) * z₁ - a * ξ + z₂ := by
        rw [mul_sub_add]
    _ = (a * (b * c * z₁) * z₁ - a * (b * ξ) * z₁ + a * z₂ * z₁) - a * ξ + z₂ := by
        rw [hz₁']
    _ = a * b * c * z₁ * z₁ - a * b * ξ * z₁ + (a * z₂ * z₁ - a * ξ) + z₂ := by
        simp only [sub_eq_add_neg, add_assoc, mul_assoc]
    _ = a * b * c * z₁ * z₁ - a * b * ξ * z₁ + c₁ + z₂ := by
        rw [hc₁ a]

/-- Multiplicative interaction identity for $\sigma^p$ and $\tau^p$: if $z_2$ is right
distributive and $-(a \cdot \xi) + a \cdot z_1 \cdot z_2 = c_2$ for all $a \in B$, then
$\sigma^p_a(b) \cdot \sigma^p_{\tau^p_b(a)}(c) =
a \cdot b \cdot c \cdot z_1 + c_2 - a \cdot \xi \cdot z_2 + z_2 \cdot z_2$. -/
theorem sigmaP_mul_sigmaP_tauP [NearBrace B] {z₁ z₂ ξ c₂ : B} (hz₂ : IsRightDistribAt B z₂)
    (hc₂ : ∀ a : B, -(a * ξ) + a * z₁ * z₂ = c₂) (a b c : B) :
    sigmaP z₁ z₂ ξ a b * sigmaP z₁ z₂ ξ (tauP z₁ z₂ ξ b a) c =
      a * b * c * z₁ + c₂ - a * ξ * z₂ + z₂ * z₂ := by
  have hz₂' := (isRightDistribAt_iff_mul_sub_add z₂).mp hz₂
  calc
    sigmaP z₁ z₂ ξ a b * sigmaP z₁ z₂ ξ (tauP z₁ z₂ ξ b a) c
      = sigmaP z₁ z₂ ξ a b * (tauP z₁ z₂ ξ b a * c * z₁ - tauP z₁ z₂ ξ b a * ξ + z₂) := rfl
    _ = sigmaP z₁ z₂ ξ a b * (tauP z₁ z₂ ξ b a * c * z₁) -
          sigmaP z₁ z₂ ξ a b * (tauP z₁ z₂ ξ b a * ξ) +
          sigmaP z₁ z₂ ξ a b * z₂ := by
        rw [mul_sub_add]
    _ = a * b * c * z₁ - a * b * ξ + sigmaP z₁ z₂ ξ a b * z₂ := by
        rw [← mul_assoc _ (tauP z₁ z₂ ξ b a * c) z₁, ← mul_assoc _ (tauP z₁ z₂ ξ b a) c,
          ← mul_assoc _ (tauP z₁ z₂ ξ b a) ξ, sigmaP_mul_tauP]
    _ = a * b * c * z₁ - a * b * ξ + (a * b * z₁ * z₂ - a * ξ * z₂ + z₂ * z₂) := by
        rw [sigmaP_apply, hz₂']
    _ = a * b * c * z₁ + (-(a * b * ξ) + (a * b) * z₁ * z₂) - a * ξ * z₂ + z₂ * z₂ := by
        simp only [sub_eq_add_neg, add_assoc, mul_assoc]
    _ = a * b * c * z₁ + c₂ - a * ξ * z₂ + z₂ * z₂ := by
        rw [hc₂ (a * b)]

/-- If $z_1$ and $z_2$ are right distributive and $a \cdot z_2 \cdot z_1 - a \cdot \xi = c_1$ is
constant in $a \in B$, then $\xi$ is also right distributive. -/
theorem isRightDistribAt_of_mul_mul_sub_eq {z₁ z₂ ξ c₁ : B}
    (hz₁ : IsRightDistribAt B z₁) (hz₂ : IsRightDistribAt B z₂)
    (hc₁ : ∀ a : B, a * z₂ * z₁ - a * ξ = c₁) : IsRightDistribAt B ξ := by
  have hmul : IsRightDistribAt B (z₂ * z₁) := hz₂.mul hz₁
  have hξ : ∀ a : B, a * ξ = -c₁ + a * (z₂ * z₁) := fun a ↦ by
    rw [← hc₁ a, neg_sub, sub_eq_add_neg, add_assoc, ← mul_assoc a z₂ z₁, neg_add_cancel,
      add_zero]
  have hprod : ∀ a : B, a * (z₂ * z₁) = c₁ + a * ξ := fun a ↦ by
    rw [hξ a, add_neg_cancel_left]
  intro a b
  rw [hξ (a + b), (isRightDistribAt_iff B _).mp hmul a b, hprod a, hprod 0, hprod b]
  simp only [sub_eq_add_neg, neg_add_rev, add_assoc, neg_add_cancel_left]

/-- If $z_1$ and $z_2$ are right distributive and $-(a \cdot \xi) + a \cdot z_1 \cdot z_2 = c_2$
is constant in $a \in B$, then $\xi$ is also right distributive. -/
theorem isRightDistribAt_of_neg_mul_add_mul_mul_eq {z₁ z₂ ξ c₂ : B}
    (hz₁ : IsRightDistribAt B z₁) (hz₂ : IsRightDistribAt B z₂)
    (hc₂ : ∀ a : B, -(a * ξ) + a * z₁ * z₂ = c₂) : IsRightDistribAt B ξ := by
  have hmul : IsRightDistribAt B (z₁ * z₂) := hz₁.mul hz₂
  have hξ : ∀ a : B, a * ξ = a * (z₁ * z₂) - c₂ := fun a ↦ by
    rw [← hc₂ a, sub_eq_add_neg, neg_add_rev, neg_neg, ← add_assoc, ← mul_assoc a z₁ z₂,
      add_neg_cancel, zero_add]
  have hprod : ∀ a : B, a * (z₁ * z₂) = a * ξ + c₂ := fun a ↦ by
    rw [hξ a, sub_add_cancel]
  intro a b
  rw [hξ (a + b), (isRightDistribAt_iff B _).mp hmul a b, hprod a, hprod 0, hprod b]
  simp only [sub_eq_add_neg, neg_add_rev, add_assoc, add_neg_cancel_left, add_neg_cancel,
    add_zero]

end MapsAndIdentities

section BraidMapAndInverse

/-- Two pair maps $(x, y) \mapsto (\sigma(x, y), \tau(y, x))$ and
$(x, y) \mapsto (\hat{\sigma}(x, y), \hat{\tau}(y, x))$ are two-sided inverses if and only if
all four component cancellation identities hold. -/
theorem inv_eq_iff_component_eqs {X : Type*} (σ τ σ' τ' : X → X → X) :
    (Function.LeftInverse (fun p : X × X ↦ (σ' p.1 p.2, τ' p.2 p.1))
        (fun p : X × X ↦ (σ p.1 p.2, τ p.2 p.1)) ∧
      Function.RightInverse (fun p : X × X ↦ (σ' p.1 p.2, τ' p.2 p.1))
        (fun p : X × X ↦ (σ p.1 p.2, τ p.2 p.1))) ↔
      ∀ x y : X,
        σ' (σ x y) (τ y x) = x ∧ τ' (τ y x) (σ x y) = y ∧
          σ (σ' x y) (τ' y x) = x ∧ τ (τ' y x) (σ' x y) = y := by
  constructor
  · rintro ⟨hL, hR⟩ x y
    have h1 := hL (x, y)
    have h2 := hR (x, y)
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  · intro h
    refine ⟨fun ⟨x, y⟩ ↦ ?_, fun ⟨x, y⟩ ↦ ?_⟩
    · exact Prod.ext (h x y).1 (h x y).2.1
    · exact Prod.ext (h x y).2.2.1 (h x y).2.2.2

variable {B : Type*} [AddGroup B] [Group B]

/-- The multi-parametric braid map
$\check{r}(a, b) = (\sigma^p_a(b), \tau^p_b(a))$ associated to parameters $z_1, z_2, \xi \in B$. -/
def pBraidMap (z₁ z₂ ξ : B) : B × B → B × B :=
  fun p ↦ (sigmaP z₁ z₂ ξ p.1 p.2, tauP z₁ z₂ ξ p.2 p.1)

/-- Definitional equality for `NearBrace.pBraidMap`. -/
theorem pBraidMap_def (z₁ z₂ ξ : B) :
    pBraidMap z₁ z₂ ξ = fun p ↦ (sigmaP z₁ z₂ ξ p.1 p.2, tauP z₁ z₂ ξ p.2 p.1) := by rfl

@[grind =]
theorem pBraidMap_apply (z₁ z₂ ξ a b : B) :
    pBraidMap z₁ z₂ ξ (a, b) = (sigmaP z₁ z₂ ξ a b, tauP z₁ z₂ ξ b a) := by rfl

/-- Left component map of `NearBrace.pBraidMap`. -/
@[grind =]
theorem ybeLeft_pBraidMap (z₁ z₂ ξ a : B) :
    _root_.YangBaxter.ybeLeft (pBraidMap z₁ z₂ ξ) a = sigmaP z₁ z₂ ξ a := by rfl

/-- Right component map of `NearBrace.pBraidMap`. -/
@[grind =]
theorem ybeRight_pBraidMap (z₁ z₂ ξ b : B) :
    _root_.YangBaxter.ybeRight (pBraidMap z₁ z₂ ξ) b = tauP z₁ z₂ ξ b := by rfl

/-- The inverse-solution left component map
$\hat{\sigma}^p_x(y) = z_2 \cdot \xi^{-1} - x \cdot \xi^{-1} + x \cdot y \cdot (z_1 \cdot \xi^{-1})$
on a near brace $B$. -/
def sigmaPHat (z₁ z₂ ξ x y : B) : B :=
  z₂ * ξ⁻¹ - x * ξ⁻¹ + x * y * (z₁ * ξ⁻¹)

/-- Definitional equality for `NearBrace.sigmaPHat`. -/
theorem sigmaPHat_def (z₁ z₂ ξ x : B) :
    sigmaPHat z₁ z₂ ξ x = fun y ↦ z₂ * ξ⁻¹ - x * ξ⁻¹ + x * y * (z₁ * ξ⁻¹) := by rfl

@[grind =]
theorem sigmaPHat_apply (z₁ z₂ ξ x y : B) :
    sigmaPHat z₁ z₂ ξ x y = z₂ * ξ⁻¹ - x * ξ⁻¹ + x * y * (z₁ * ξ⁻¹) := by rfl

/-- The inverse-solution right component map
$\hat{\tau}^p_y(x) = (\hat{\sigma}^p_x(y))^{-1} \cdot x \cdot y$ on a near brace $B$. -/
def tauPHat (z₁ z₂ ξ y x : B) : B :=
  (sigmaPHat z₁ z₂ ξ x y)⁻¹ * x * y

/-- Definitional equality for `NearBrace.tauPHat`. -/
theorem tauPHat_def (z₁ z₂ ξ y : B) :
    tauPHat z₁ z₂ ξ y = fun x ↦ (sigmaPHat z₁ z₂ ξ x y)⁻¹ * x * y := by rfl

@[grind =]
theorem tauPHat_apply (z₁ z₂ ξ y x : B) :
    tauPHat z₁ z₂ ξ y x = (sigmaPHat z₁ z₂ ξ x y)⁻¹ * x * y := by rfl

/-- Fundamental factorization $\hat{\sigma}^p_x(y) \cdot \hat{\tau}^p_y(x) = x \cdot y$ for the
inverse candidate maps. -/
theorem sigmaPHat_mul_tauPHat (z₁ z₂ ξ x y : B) :
    sigmaPHat z₁ z₂ ξ x y * tauPHat z₁ z₂ ξ y x = x * y := by
  rw [tauPHat_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Explicit inverse candidate map
$\check{r}^*(x, y) = (\hat{\sigma}^p_x(y), \hat{\tau}^p_y(x))$ for `NearBrace.pBraidMap`. -/
def pBraidMapInv (z₁ z₂ ξ : B) : B × B → B × B :=
  fun p ↦ (sigmaPHat z₁ z₂ ξ p.1 p.2, tauPHat z₁ z₂ ξ p.2 p.1)

/-- Definitional equality for `NearBrace.pBraidMapInv`. -/
theorem pBraidMapInv_def (z₁ z₂ ξ : B) :
    pBraidMapInv z₁ z₂ ξ =
      fun p ↦ (sigmaPHat z₁ z₂ ξ p.1 p.2, tauPHat z₁ z₂ ξ p.2 p.1) := by rfl

@[grind =]
theorem pBraidMapInv_apply (z₁ z₂ ξ x y : B) :
    pBraidMapInv z₁ z₂ ξ (x, y) = (sigmaPHat z₁ z₂ ξ x y, tauPHat z₁ z₂ ξ y x) := by rfl

private theorem sigmaPHat_sigmaP {z₁ z₂ ξ : B} (hξ : IsRightDistribAt B ξ) (x y : B) :
    sigmaPHat z₁ z₂ ξ (sigmaP z₁ z₂ ξ x y) (tauP z₁ z₂ ξ y x) = x := by
  have hξinv := (isRightDistribAt_iff_mul_sub_add ξ⁻¹).mp hξ.inv
  rw [sigmaPHat_apply, sigmaP_mul_tauP, sigmaP_apply, hξinv]
  simp only [mul_assoc, mul_inv_cancel, mul_one]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_neg_cancel_left,
    neg_add_cancel, add_zero]

private theorem sigmaP_sigmaPHat {z₁ z₂ ξ : B} (hξ : IsRightDistribAt B ξ) (x y : B) :
    sigmaP z₁ z₂ ξ (sigmaPHat z₁ z₂ ξ x y) (tauPHat z₁ z₂ ξ y x) = x := by
  have hξ' := (isRightDistribAt_iff_mul_sub_add ξ).mp hξ
  rw [sigmaP_apply, sigmaPHat_mul_tauPHat, sigmaPHat_apply, hξ']
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_neg_cancel_left,
    neg_add_cancel, add_zero]

/-- When $\xi$ satisfies right distributivity, `NearBrace.pBraidMapInv` is a left inverse to
`NearBrace.pBraidMap`. -/
theorem pBraidMapInv_leftInverse {z₁ z₂ ξ : B} (hξ : IsRightDistribAt B ξ) :
    Function.LeftInverse (pBraidMapInv z₁ z₂ ξ) (pBraidMap z₁ z₂ ξ) := by
  intro ⟨x, y⟩
  have h1 := sigmaPHat_sigmaP (z₁ := z₁) (z₂ := z₂) hξ x y
  refine Prod.ext h1 ?_
  simp only [pBraidMap_apply, pBraidMapInv_apply]
  rw [tauPHat_apply, h1, mul_assoc x⁻¹, sigmaP_mul_tauP, inv_mul_cancel_left]

/-- When $\xi$ satisfies right distributivity, `NearBrace.pBraidMapInv` is a right inverse to
`NearBrace.pBraidMap`. -/
theorem pBraidMapInv_rightInverse {z₁ z₂ ξ : B} (hξ : IsRightDistribAt B ξ) :
    Function.RightInverse (pBraidMapInv z₁ z₂ ξ) (pBraidMap z₁ z₂ ξ) := by
  intro ⟨x, y⟩
  have h1 := sigmaP_sigmaPHat (z₁ := z₁) (z₂ := z₂) hξ x y
  refine Prod.ext h1 ?_
  simp only [pBraidMapInv_apply, pBraidMap_apply]
  rw [tauP_apply, h1, mul_assoc x⁻¹, sigmaPHat_mul_tauPHat, inv_mul_cancel_left]

/-- When $\xi$ satisfies right distributivity, `NearBrace.pBraidMap` is bijective on
$B \times B$. -/
theorem bijective_pBraidMap {z₁ z₂ ξ : B} (hξ : IsRightDistribAt B ξ) :
    Function.Bijective (pBraidMap z₁ z₂ ξ) :=
  ⟨(pBraidMapInv_leftInverse hξ).injective, (pBraidMapInv_rightInverse hξ).surjective⟩

end BraidMapAndInverse

section MainTheorems

variable {B : Type*} [AddGroup B] [Group B] [NearBrace B]

/-- If $z_1$ and $z_2$ are right distributive in a near brace $B$ and there exist $c_1, c_2 \in B$
such that $a \cdot z_2 \cdot z_1 - a \cdot \xi = c_1$ and
$-(a \cdot \xi) + a \cdot z_1 \cdot z_2 = c_2$ for all $a \in B$, then `NearBrace.pBraidMap`
is a $p$-braiding on the multiplicative group $(B, \cdot)$. -/
theorem isPBraiding_pBraidMap {z₁ z₂ ξ c₁ c₂ : B}
    (hz₁ : IsRightDistribAt B z₁) (hz₂ : IsRightDistribAt B z₂)
    (hc₁ : ∀ a : B, a * z₂ * z₁ - a * ξ = c₁)
    (hc₂ : ∀ a : B, -(a * ξ) + a * z₁ * z₂ = c₂) :
    YangBaxter.IsPBraiding (pBraidMap z₁ z₂ ξ) := by
  have hξ : IsRightDistribAt B ξ := isRightDistribAt_of_mul_mul_sub_eq hz₁ hz₂ hc₁
  refine ⟨bijective_pBraidMap hξ,
    (_root_.YangBaxter.isLeftRightNondegenerate_iff _).mpr
      ⟨fun a ↦ bijective_sigmaP z₁ z₂ ξ a, fun b ↦ bijective_tauP z₁ z₂ ξ b⟩,
    fun x y ↦ (sigmaP_mul_tauP z₁ z₂ ξ x y).symm,
    fun a b ↦ a * b * z₁ * z₁ - a * ξ * z₁ + c₁ + z₂,
    fun a b ↦ a * b * z₁ + c₂ - a * ξ * z₂ + z₂ * z₂,
    fun a ↦ ?_, fun a ↦ ?_, fun x y w ↦ ?_, fun x y w ↦ ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun u ↦ a⁻¹ * (u - z₂ - c₁ + a * ξ * z₁) * z₁⁻¹ * z₁⁻¹, fun b ↦ ?_, fun u ↦ ?_⟩
    · dsimp only
      simp only [add_sub_cancel_right, sub_add_cancel, mul_assoc, mul_inv_cancel, mul_one,
        inv_mul_cancel_left]
    · dsimp only
      simp only [mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left, sub_add_cancel,
        add_sub_cancel_right]
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun u ↦ a⁻¹ * (u - z₂ * z₂ + a * ξ * z₂ - c₂) * z₁⁻¹, fun b ↦ ?_, fun u ↦ ?_⟩
    · dsimp only
      simp only [add_sub_cancel_right, sub_add_cancel, mul_assoc, mul_inv_cancel, mul_one,
        inv_mul_cancel_left]
    · dsimp only
      simp only [mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left, sub_add_cancel,
        add_sub_cancel_right]
  · simp only [_root_.YangBaxter.map23_apply, _root_.YangBaxter.map12_apply, pBraidMap_apply]
    have hfst : sigmaP z₁ z₂ ξ x (sigmaP z₁ z₂ ξ y w) =
        (x * y) * w * z₁ * z₁ - (x * y) * ξ * z₁ + c₁ + z₂ :=
      sigmaP_sigmaP hz₁ hc₁ x y w
    refine Prod.ext hfst ?_
    dsimp only
    simp only [tauP_apply, hfst, mul_assoc, mul_inv_cancel_left]
  · simp only [_root_.YangBaxter.map12_apply, _root_.YangBaxter.map23_apply, pBraidMap_apply]
    have hfst : sigmaP z₁ z₂ ξ x y * sigmaP z₁ z₂ ξ (tauP z₁ z₂ ξ y x) w =
        x * (y * w) * z₁ + c₂ - x * ξ * z₂ + z₂ * z₂ := by
      rw [sigmaP_mul_sigmaP_tauP hz₂ hc₂ x y w, mul_assoc x y w]
    have hfst' :
        (sigmaP z₁ z₂ ξ x y * sigmaP z₁ z₂ ξ (tauP z₁ z₂ ξ y x) w)⁻¹ =
          (x * (y * w) * z₁ + c₂ - x * ξ * z₂ + z₂ * z₂)⁻¹ :=
      congrArg Inv.inv hfst
    have htau :
        tauP z₁ z₂ ξ w (tauP z₁ z₂ ξ y x) =
          (sigmaP z₁ z₂ ξ (tauP z₁ z₂ ξ y x) w)⁻¹ * tauP z₁ z₂ ξ y x * w := rfl
    have htau2 :
        tauP z₁ z₂ ξ y x * w = (sigmaP z₁ z₂ ξ x y)⁻¹ * (x * (y * w)) := by
      rw [tauP_apply]
      simp only [mul_assoc]
    refine Prod.ext hfst ?_
    dsimp only
    rw [htau, ← hfst', mul_inv_rev, mul_assoc _ (tauP z₁ z₂ ξ y x) w, htau2]
    simp only [mul_assoc]

/-- Under the hypotheses of `NearBrace.isPBraiding_pBraidMap`, `NearBrace.pBraidMap` is a
non-degenerate set-theoretic solution of the Yang--Baxter (braid) equation. -/
theorem isNondegenerateYBESolution_pBraidMap {z₁ z₂ ξ c₁ c₂ : B}
    (hz₁ : IsRightDistribAt B z₁) (hz₂ : IsRightDistribAt B z₂)
    (hc₁ : ∀ a : B, a * z₂ * z₁ - a * ξ = c₁)
    (hc₂ : ∀ a : B, -(a * ξ) + a * z₁ * z₂ = c₂) :
    _root_.YangBaxter.IsNondegenerateYBESolution (pBraidMap z₁ z₂ ξ) :=
  (isPBraiding_pBraidMap hz₁ hz₂ hc₁ hc₂).isNondegenerateYBESolution

/-- Under the hypotheses of `NearBrace.isPBraiding_pBraidMap`, `NearBrace.pBraidMap` satisfies
the set-theoretic braid equation. -/
theorem isYBESolution_pBraidMap {z₁ z₂ ξ c₁ c₂ : B}
    (hz₁ : IsRightDistribAt B z₁) (hz₂ : IsRightDistribAt B z₂)
    (hc₁ : ∀ a : B, a * z₂ * z₁ - a * ξ = c₁)
    (hc₂ : ∀ a : B, -(a * ξ) + a * z₁ * z₂ = c₂) :
    _root_.YangBaxter.IsYBESolution (pBraidMap z₁ z₂ ξ) :=
  (isNondegenerateYBESolution_pBraidMap hz₁ hz₂ hc₁ hc₂).1

end MainTheorems

section Witnesses

private theorem trivialNearBrace_isRightDistribAt {G : Type*} [Group G] {κ : Subgroup.center G}
    (z : TrivialNearBrace G κ) : IsRightDistribAt (TrivialNearBrace G κ) z := by
  intro a b
  apply TrivialNearBrace.ext
  simp only [TrivialNearBrace.toMul_mul, TrivialNearBrace.toMul_add, TrivialNearBrace.toMul_sub,
    TrivialNearBrace.toMul_zero, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Nontrivial near-brace witness with $0 \ne 1$ and multi-parametric solution
`NearBrace.pBraidMap` forming a $p$-braiding and non-degenerate Yang--Baxter solution distinct
from `Prod.swap`. -/
theorem exists_nontrivial_nearBrace_pBraidMap_ne_swap :
    ∃ (B : Type) (instAdd : AddGroup B) (instMul : Group B) (z₁ z₂ ξ : B),
      @NearBrace B instAdd instMul ∧ Nontrivial B ∧
        @Zero.zero B instAdd.toZero ≠ @One.one B instMul.toOne ∧
        @YangBaxter.IsPBraiding B instMul (@pBraidMap B instAdd instMul z₁ z₂ ξ) ∧
        @_root_.YangBaxter.IsNondegenerateYBESolution B
          (@pBraidMap B instAdd instMul z₁ z₂ ξ) ∧
        @pBraidMap B instAdd instMul z₁ z₂ ξ ≠ Prod.swap := by
  let κ : Subgroup.center (Multiplicative (ZMod 3)) :=
    ⟨Multiplicative.ofAdd (1 : ZMod 3), Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g _⟩
  let z₁ : TrivialNearBrace (Multiplicative (ZMod 3)) κ :=
    TrivialNearBrace.ofMul (Multiplicative.ofAdd (1 : ZMod 3))
  let z₂ : TrivialNearBrace (Multiplicative (ZMod 3)) κ :=
    TrivialNearBrace.ofMul (Multiplicative.ofAdd (1 : ZMod 3))
  let ξ : TrivialNearBrace (Multiplicative (ZMod 3)) κ := 1
  have h01 : (0 : TrivialNearBrace (Multiplicative (ZMod 3)) κ) ≠ 1 := by
    apply TrivialNearBrace.zero_ne_one_of_ne_one
    intro h
    have h1 : (1 : ZMod 3) = 0 := Multiplicative.ofAdd.injective h
    revert h1
    decide
  have hc₁ : ∀ a : TrivialNearBrace (Multiplicative (ZMod 3)) κ,
      a * z₂ * z₁ - a * ξ = z₂ * z₁ * ξ⁻¹ * 0 := fun a ↦ TrivialNearBrace.ext (by
    simp only [TrivialNearBrace.toMul_sub, TrivialNearBrace.toMul_mul,
      TrivialNearBrace.toMul_zero, mul_inv_rev, mul_assoc]
    calc
      a.toMul * (z₂.toMul * (z₁.toMul * (ξ.toMul⁻¹ * (a.toMul⁻¹ * κ.1))))
        = (a.toMul * a.toMul⁻¹) * (z₂.toMul * (z₁.toMul * (ξ.toMul⁻¹ * κ.1))) := by ac_rfl
      _ = z₂.toMul * (z₁.toMul * (ξ⁻¹.toMul * κ.1)) := by
        rw [mul_inv_cancel, one_mul, TrivialNearBrace.toMul_inv])
  have hc₂ : ∀ a : TrivialNearBrace (Multiplicative (ZMod 3)) κ,
      -(a * ξ) + a * z₁ * z₂ = 0 * ξ⁻¹ * z₁ * z₂ := fun a ↦ TrivialNearBrace.ext (by
    simp only [TrivialNearBrace.toMul_add, TrivialNearBrace.toMul_neg,
      TrivialNearBrace.toMul_mul, TrivialNearBrace.toMul_zero, mul_inv_rev, mul_assoc]
    calc
      κ.1 * (ξ.toMul⁻¹ * (a.toMul⁻¹ * (κ.1 * (κ.1⁻¹ * (a.toMul * (z₁.toMul * z₂.toMul))))))
        = (a.toMul * a.toMul⁻¹) * (κ.1 * κ.1⁻¹) *
            (κ.1 * (ξ.toMul⁻¹ * (z₁.toMul * z₂.toMul))) := by ac_rfl
      _ = κ.1 * (ξ⁻¹.toMul * (z₁.toMul * z₂.toMul)) := by
        rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul, TrivialNearBrace.toMul_inv])
  refine ⟨TrivialNearBrace (Multiplicative (ZMod 3)) κ, inferInstance, inferInstance,
    z₁, z₂, ξ, inferInstance, inferInstance, h01,
    isPBraiding_pBraidMap (trivialNearBrace_isRightDistribAt z₁)
      (trivialNearBrace_isRightDistribAt z₂) hc₁ hc₂,
    isNondegenerateYBESolution_pBraidMap (trivialNearBrace_isRightDistribAt z₁)
      (trivialNearBrace_isRightDistribAt z₂) hc₁ hc₂,
    fun h ↦ ?_⟩
  have h1 := congrArg (fun m ↦ (m (1, 1)).1) h
  have h2 : (1 : ZMod 3) + 1 = 0 := by
    have hmul := congrArg TrivialNearBrace.toMul h1
    simp only [pBraidMap_apply, sigmaP_apply, Prod.fst_swap, TrivialNearBrace.toMul_add,
      TrivialNearBrace.toMul_sub, TrivialNearBrace.toMul_one, mul_one, one_mul] at hmul
    rw [TrivialNearBrace.toMul_one, inv_one, mul_one, mul_inv_cancel_right] at hmul
    exact Multiplicative.ofAdd.injective hmul
  revert h2
  decide

/-- Concrete non-swap witness on `ZMod4LeftBrace`: `NearBrace.pBraidMap (1 : ZMod4LeftBrace) 1 1`
is a $p$-braiding and non-degenerate Yang--Baxter solution distinct from `Prod.swap`. -/
theorem zmod4LeftBrace_pBraidMap_ne_swap :
    YangBaxter.IsPBraiding (pBraidMap (1 : ZMod4LeftBrace) 1 1) ∧
      _root_.YangBaxter.IsNondegenerateYBESolution (pBraidMap (1 : ZMod4LeftBrace) 1 1) ∧
      pBraidMap (1 : ZMod4LeftBrace) 1 1 ≠ Prod.swap := by
  have h1 : IsRightDistribAt ZMod4LeftBrace 1 := isRightDistribAt_one
  have hc₁ : ∀ a : ZMod4LeftBrace, a * 1 * 1 - a * 1 = 0 := fun a ↦ by
    rw [mul_one, mul_one, sub_self]
  have hc₂ : ∀ a : ZMod4LeftBrace, -(a * 1) + a * 1 * 1 = 0 := fun a ↦ by
    rw [mul_one, mul_one, neg_add_cancel]
  refine ⟨isPBraiding_pBraidMap h1 h1 hc₁ hc₂,
    isNondegenerateYBESolution_pBraidMap h1 h1 hc₁ hc₂, fun h ↦ ?_⟩
  have hmk := congrArg (fun m ↦ (m (ZMod4LeftBrace.mk 1, ZMod4LeftBrace.mk 1)).1) h
  have hval := congrArg ZMod4LeftBrace.val hmk
  simp only [pBraidMap_apply, sigmaP_apply, Prod.fst_swap, mul_one,
    _root_.SkewLeftBrace.one_eq_zero, add_zero, ZMod4LeftBrace.val_sub,
    ZMod4LeftBrace.val_mul] at hval
  revert hval
  decide

end Witnesses

end NearBrace

end MultiParametricNearBrace

end PaperLib
