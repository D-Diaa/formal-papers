module

public import PaperLib.AlgebraicTopology.Duality.PoincareDuality

import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# Homological Transverse Intersection Product on Poincaré Duality Spaces

This module develops the homological transverse intersection product
`PaperLib.TopologicalSpace.poincareIntersection` on an $R$-oriented Poincaré duality space
`[IsPoincareDualitySpace R n M]` over a commutative ring $R$, transporting `TopCat.singularCup`
across `TopologicalSpace.poincareCapEquiv` to obtain
$H_k(M; R) \to_R H_l(M; R) \to_R H_m(M; R)$ ($p + k = n$, $q + l = n$, $(p + q) + m = n$),
together with direct cap-product evaluation, two-sided unitality of
`TopologicalSpace.fundamentalClass`, Koszul codimension graded commutativity, odd-codimension
self-intersection torsion/vanishing, and associativity, proved under standard Lean axioms.

## Main definitions

- `PaperLib.TopologicalSpace.poincareIntersection`: homological transverse intersection product on
  `[IsPoincareDualitySpace R n M]`.

## Main results

- `PaperLib.TopologicalSpace.poincareIntersection_poincareCapEquiv`,
  `PaperLib.TopologicalSpace.poincareCapEquiv_symm_poincareIntersection`,
  `PaperLib.TopologicalSpace.poincareIntersection_eq_singularCapWith`: Poincaré duality
  intertwining and direct cap-product evaluation.
- `PaperLib.TopologicalSpace.poincareCapEquiv_symm_fundamentalClass`,
  `PaperLib.TopologicalSpace.poincareIntersection_fundamentalClass_left`,
  `PaperLib.TopologicalSpace.poincareIntersection_fundamentalClass_right`: two-sided unitality of
  `TopologicalSpace.fundamentalClass`.
- `PaperLib.TopologicalSpace.poincareIntersection_comm`,
  `PaperLib.TopologicalSpace.poincareIntersection_comm_of_even_mul`,
  `PaperLib.TopologicalSpace.two_smul_poincareIntersection_self_eq_zero_of_odd`,
  `PaperLib.TopologicalSpace.poincareIntersection_self_eq_zero_of_odd`,
  `PaperLib.TopologicalSpace.poincareIntersection_assoc`: Koszul codimension graded commutativity,
  odd-codimension self-intersection vanishing, and associativity.

## References

* A. Dold, *Lectures on Algebraic Topology* (1972), Springer, Chapters VII–VIII,
  doi:10.1007/978-3-662-00756-3, ISBN 3-540-05777-3.
* [A. Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf) (2002),
  Cambridge University Press, Sections 3.2–3.3, ISBN 0-521-79540-0, Zbl 1044.55001.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology TopologicalSpace

universe w

namespace PaperLib

namespace TopologicalSpace

section PrivateCupHelpers

private lemma singularCup_comm_unit (X : TopCat.{w}) {R : Type w} [CommRing R] {p q n : ℕ}
    (h : p + q = n) (h' : q + p = n)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom q p n h' β α =
      ((-1 : ℤ) ^ (p * q)) •
        X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p q n h α β :=
  X.singularCup_gradedComm_tensorUnit R (M := 𝟙_ (ModuleCat.{w} R))
    (μ := (λ_ (𝟙_ (ModuleCat.{w} R))).hom)
    (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
      Category.comp_id]) h α β

end PrivateCupHelpers

/-! ### 1. Homological transverse intersection product on Poincaré duality spaces -/

section PoincareIntersection

variable (R : Type w) [CommRing R] (n : ℕ) (M : Type w) [TopologicalSpace M]
  [IsPoincareDualitySpace R n M]

/-- **Homological transverse intersection product** $H_k(M; R) \to_R H_l(M; R) \to_R H_m(M; R)$ on
an $R$-oriented Poincaré duality space $M$ of formal dimension $n$ ($p + k = n$, $q + l = n$,
$(p + q) + m = n$), transporting `TopCat.singularCup` across
`TopologicalSpace.poincareCapEquiv`. -/
def poincareIntersection {p k q l m : ℕ} (hpk : p + k = n) (hql : q + l = n)
    (hpqm : (p + q) + m = n) :
    ((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M) →ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{w} R) l).obj (ModuleCat.of R R)).obj (TopCat.of M) →ₗ[R]
        ((singularHomologyFunctor (ModuleCat.{w} R) m).obj (ModuleCat.of R R)).obj (TopCat.of M) :=
  LinearMap.compr₂
    (((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
      p q (p + q) rfl).compl₁₂
      (poincareCapEquiv R n M hpk).symm.toLinearMap (poincareCapEquiv R n M hql).symm.toLinearMap)
    (poincareCapEquiv R n M hpqm).toLinearMap

/-- Definitional unfolding of `PaperLib.TopologicalSpace.poincareIntersection`. -/
theorem poincareIntersection_def {p k q l m : ℕ} (hpk : p + k = n) (hql : q + l = n)
    (hpqm : (p + q) + m = n) :
    poincareIntersection R n M hpk hql hpqm =
      LinearMap.compr₂
        (((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p q (p + q) rfl).compl₁₂
          (poincareCapEquiv R n M hpk).symm.toLinearMap
          (poincareCapEquiv R n M hql).symm.toLinearMap)
        (poincareCapEquiv R n M hpqm).toLinearMap := by
  unfold poincareIntersection
  rfl

/-- Pointwise evaluation of `PaperLib.TopologicalSpace.poincareIntersection` via
`TopCat.singularCup` and `TopologicalSpace.poincareCapEquiv`. -/
@[grind =]
theorem poincareIntersection_apply {p k q l m : ℕ} (hpk : p + k = n) (hql : q + l = n)
    (hpqm : (p + q) + m = n)
    (x :
      ((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M))
    (y :
      ((singularHomologyFunctor (ModuleCat.{w} R) l).obj (ModuleCat.of R R)).obj (TopCat.of M)) :
    poincareIntersection R n M hpk hql hpqm x y =
      poincareCapEquiv R n M hpqm
        ((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p q (p + q) rfl ((poincareCapEquiv R n M hpk).symm x)
          ((poincareCapEquiv R n M hql).symm y)) := by
  unfold poincareIntersection
  rfl

/-- **Poincaré duality intertwines `TopCat.singularCup` with
`PaperLib.TopologicalSpace.poincareIntersection`**. -/
@[grind =]
theorem poincareIntersection_poincareCapEquiv {p k q l m : ℕ} (hpk : p + k = n) (hql : q + l = n)
    (hpqm : (p + q) + m = n)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    poincareIntersection R n M hpk hql hpqm
        (poincareCapEquiv R n M hpk α) (poincareCapEquiv R n M hql β) =
      poincareCapEquiv R n M hpqm
        ((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p q (p + q) rfl α β) := by
  rw [poincareIntersection_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Inverse `TopologicalSpace.poincareCapEquiv` sends
`PaperLib.TopologicalSpace.poincareIntersection x y` to the cup product of dual cohomology
classes. -/
@[grind =]
theorem poincareCapEquiv_symm_poincareIntersection {p k q l m : ℕ} (hpk : p + k = n)
    (hql : q + l = n) (hpqm : (p + q) + m = n)
    (x : ((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M))
    (y : ((singularHomologyFunctor (ModuleCat.{w} R) l).obj (ModuleCat.of R R)).obj (TopCat.of M)) :
    (poincareCapEquiv R n M hpqm).symm (poincareIntersection R n M hpk hql hpqm x y) =
      (TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
        p q (p + q) rfl ((poincareCapEquiv R n M hpk).symm x)
        ((poincareCapEquiv R n M hql).symm y) :=
  (poincareCapEquiv R n M hpqm).symm_apply_apply _

/-- **Direct cap-product formula** via `TopCat.singularCapWith_assoc`: $x \pitchfork y$ equals
capping $x \in H_k(M; R)$ with `(poincareCapEquiv R n M hql).symm y`. -/
theorem poincareIntersection_eq_singularCapWith {p k q l m : ℕ} (hpk : p + k = n) (hql : q + l = n)
    (hpqm : (p + q) + m = n) (hqm : q + m = k)
    (x : ((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M))
    (y : ((singularHomologyFunctor (ModuleCat.{w} R) l).obj (ModuleCat.of R R)).obj (TopCat.of M)) :
    poincareIntersection R n M hpk hql hpqm x y =
      (TopCat.of M).singularCapWith R q m k hqm x ((poincareCapEquiv R n M hql).symm y) := by
  rw [poincareIntersection_apply, poincareCapEquiv_apply,
    ← (TopCat.of M).singularCapWith_assoc R hpk hqm hpqm (fundamentalClass R n M)]
  exact congrArg (fun z ↦ (TopCat.of M).singularCapWith R q m k hqm z _)
    ((poincareCapEquiv R n M hpk).apply_symm_apply x)

/-- Inverse image of `TopologicalSpace.fundamentalClass R n M` in degree $0$ is
$1_M \in H^0(M; R)$. -/
@[simp, grind =]
theorem poincareCapEquiv_symm_fundamentalClass (h0n : 0 + n = n) :
    (poincareCapEquiv R n M h0n).symm (fundamentalClass R n M) =
      ((TopCat.of M).singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ 0
        ((TopCat.of M).constSingularCocycle R (𝟙 (ModuleCat.of R R))) :=
  (poincareCapEquiv R n M h0n).injective <| (LinearEquiv.apply_symm_apply _ _).trans
    ((TopCat.of M).singularCapWith_constSingularCocycle_one R n h0n (fundamentalClass R n M)).symm

/-- **Left unitality of `TopologicalSpace.fundamentalClass`**: $[M] \pitchfork y = y$. -/
@[simp, grind =]
theorem poincareIntersection_fundamentalClass_left {q l : ℕ} (h0n : 0 + n = n) (hql : q + l = n)
    (h0ql : (0 + q) + l = n)
    (y : ((singularHomologyFunctor (ModuleCat.{w} R) l).obj (ModuleCat.of R R)).obj (TopCat.of M)) :
    poincareIntersection R n M h0n hql h0ql (fundamentalClass R n M) y = y := by
  rw [poincareIntersection_eq_singularCapWith R n M h0n hql h0ql hql, ← poincareCapEquiv_apply]
  exact (poincareCapEquiv R n M hql).apply_symm_apply y

/-- **Right unitality of `TopologicalSpace.fundamentalClass`**: $x \pitchfork [M] = x$. -/
@[simp, grind =]
theorem poincareIntersection_fundamentalClass_right {p k : ℕ} (hpk : p + k = n) (h0n : 0 + n = n)
    (hp0k : (p + 0) + k = n)
    (x : ((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M)) :
    poincareIntersection R n M hpk h0n hp0k x (fundamentalClass R n M) = x := by
  rw [poincareIntersection_eq_singularCapWith R n M hpk h0n hp0k (Nat.zero_add k),
    poincareCapEquiv_symm_fundamentalClass R n M h0n,
    (TopCat.of M).singularCapWith_constSingularCocycle_one R k (Nat.zero_add k)]

/-- **Koszul codimension graded commutativity**: $y \pitchfork x = (-1)^{pq} (x \pitchfork y)$. -/
theorem poincareIntersection_comm {p k q l m : ℕ} (hpk : p + k = n) (hql : q + l = n)
    (hpqm : (p + q) + m = n) (hqpm : (q + p) + m = n)
    (x : ((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M))
    (y : ((singularHomologyFunctor (ModuleCat.{w} R) l).obj (ModuleCat.of R R)).obj (TopCat.of M)) :
    poincareIntersection R n M hql hpk hqpm y x =
      ((-1 : ℤ) ^ (p * q)) • poincareIntersection R n M hpk hql hpqm x y := by
  rw [poincareIntersection_apply, poincareIntersection_apply]
  -- Generalize `q + p` so `Nat.add_comm` transports `poincareCapEquiv` cleanly without `cast`.
  have haux : ∀ {r : ℕ} (hr : q + p = r) (hrm : r + m = n),
      poincareCapEquiv R n M hrm
        ((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          q p r hr ((poincareCapEquiv R n M hql).symm y) ((poincareCapEquiv R n M hpk).symm x)) =
      ((-1 : ℤ) ^ (p * q)) • poincareCapEquiv R n M hpqm
        ((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p q (p + q) rfl ((poincareCapEquiv R n M hpk).symm x)
          ((poincareCapEquiv R n M hql).symm y)) := by
    intro r hr hrm
    obtain rfl : p + q = r := (Nat.add_comm p q).trans hr
    rw [show poincareCapEquiv R n M hrm = poincareCapEquiv R n M hpqm from rfl,
      singularCup_comm_unit (TopCat.of M) rfl hr, map_zsmul]
  exact haux rfl hqpm

/-- When $p \cdot q$ is even, `PaperLib.TopologicalSpace.poincareIntersection` is strictly
commutative. -/
theorem poincareIntersection_comm_of_even_mul {p k q l m : ℕ} (hpk : p + k = n) (hql : q + l = n)
    (hpqm : (p + q) + m = n) (hqpm : (q + p) + m = n) (hev : Even (p * q))
    (x : ((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M))
    (y : ((singularHomologyFunctor (ModuleCat.{w} R) l).obj (ModuleCat.of R R)).obj (TopCat.of M)) :
    poincareIntersection R n M hql hpk hqpm y x = poincareIntersection R n M hpk hql hpqm x y := by
  rw [poincareIntersection_comm R n M hpk hql hpqm hqpm x y, hev.neg_one_pow, one_zsmul]

/-- **Twice an odd-codimension self-intersection vanishes**: when $p$ is odd,
$2 (x \pitchfork x) = 0$ for every $x \in H_k(M; R)$. -/
theorem two_smul_poincareIntersection_self_eq_zero_of_odd {p k m : ℕ} (hp : Odd p)
    (hpk : p + k = n) (hppm : (p + p) + m = n)
    (x : ((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M)) :
    (2 : R) • poincareIntersection R n M hpk hpk hppm x x = 0 := by
  have hcomm := poincareIntersection_comm R n M hpk hpk hppm hppm x x
  rw [(hp.mul hp).neg_one_pow, neg_one_smul] at hcomm
  rw [← Nat.cast_ofNat (R := R), Nat.cast_smul_eq_nsmul, two_smul]
  nth_rw 1 [hcomm]
  exact neg_add_cancel _

/-- **Odd-codimension self-intersection vanishes** when $2$ is invertible in $R$: for odd $p$
and $x \in H_k(M; R)$, $x \pitchfork x = 0$. -/
theorem poincareIntersection_self_eq_zero_of_odd [Invertible (2 : R)] {p k m : ℕ} (hp : Odd p)
    (hpk : p + k = n) (hppm : (p + p) + m = n)
    (x : ((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M)) :
    poincareIntersection R n M hpk hpk hppm x x = 0 := by
  rw [← one_smul R (poincareIntersection R n M hpk hpk hppm x x), ← invOf_mul_self (2 : R),
    mul_smul, two_smul_poincareIntersection_self_eq_zero_of_odd R n M hp hpk hppm x, smul_zero]

/-- **Associativity of `PaperLib.TopologicalSpace.poincareIntersection`** across three homology
classes. -/
theorem poincareIntersection_assoc {p k q l r s a b m : ℕ}
    (hpk : p + k = n) (hql : q + l = n) (hrs : r + s = n) (hpqa : (p + q) + a = n)
    (hqrb : (q + r) + b = n) (hpq_rm : ((p + q) + r) + m = n) (hp_qrm : (p + (q + r)) + m = n)
    (x : ((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M))
    (y : ((singularHomologyFunctor (ModuleCat.{w} R) l).obj (ModuleCat.of R R)).obj (TopCat.of M))
    (z : ((singularHomologyFunctor (ModuleCat.{w} R) s).obj (ModuleCat.of R R)).obj (TopCat.of M)) :
    poincareIntersection R n M hpqa hrs hpq_rm
        (poincareIntersection R n M hpk hql hpqa x y) z =
      poincareIntersection R n M hpk hqrb hp_qrm
        x (poincareIntersection R n M hql hrs hqrb y z) := by
  rw [poincareIntersection_apply, poincareCapEquiv_symm_poincareIntersection,
    poincareIntersection_apply, poincareCapEquiv_symm_poincareIntersection]
  -- Generalize `p + (q + r)` so `Nat.add_assoc` aligns the codimension of `poincareCapEquiv`.
  have haux : ∀ {t : ℕ} (ht : p + (q + r) = t) (htm : t + m = n),
      poincareCapEquiv R n M hpq_rm
        ((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          (p + q) r ((p + q) + r) rfl
          ((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
            p q (p + q) rfl ((poincareCapEquiv R n M hpk).symm x)
            ((poincareCapEquiv R n M hql).symm y))
          ((poincareCapEquiv R n M hrs).symm z)) =
      poincareCapEquiv R n M htm
        ((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p (q + r) t ht
          ((poincareCapEquiv R n M hpk).symm x)
          ((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
            q r (q + r) rfl ((poincareCapEquiv R n M hql).symm y)
            ((poincareCapEquiv R n M hrs).symm z))) := by
    intro t ht htm
    obtain rfl : (p + q) + r = t := (Nat.add_assoc p q r).trans ht
    rw [show poincareCapEquiv R n M htm = poincareCapEquiv R n M hpq_rm from rfl]
    exact congrArg (poincareCapEquiv R n M hpq_rm)
      (TopCat.singularCup_assoc_unit (TopCat.of M) R rfl rfl rfl ht _ _ _)
  exact haux rfl hp_qrm

end PoincareIntersection

-- Non-vacuity check on a genuine nontrivial compact Poincaré duality manifold (`TopCat.sphere`).
example (R : Type w) [CommRing R] (m : ℕ) :
    poincareIntersection R (m + 1) (TopCat.sphere.{w} (m + 1)) (Nat.zero_add (m + 1))
        (Nat.zero_add (m + 1)) (Nat.zero_add (m + 1))
        (fundamentalClass R (m + 1) (TopCat.sphere.{w} (m + 1)))
        (fundamentalClass R (m + 1) (TopCat.sphere.{w} (m + 1))) =
      fundamentalClass R (m + 1) (TopCat.sphere.{w} (m + 1)) := by
  simp

example (x : ((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
    (TopCat.of (TopCat.sphere.{0} 2))) :
    poincareIntersection ℚ 2 (TopCat.sphere.{0} 2) (m := 0) rfl rfl rfl x x = 0 :=
  poincareIntersection_self_eq_zero_of_odd ℚ 2 (TopCat.sphere.{0} 2) odd_one rfl rfl x

end TopologicalSpace

end PaperLib

end

end
