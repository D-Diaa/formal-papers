/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import TauCeti.LinearAlgebra.Orientation.Transverse

import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Ray

/-!
# Half-Spaces, Defining Linear Forms, Trailing Normals, and Codimension-Two Corners

For a $(k + 1)$-dimensional vector space $V$ over a strictly linearly ordered field $K$ oriented by
$o \in \mathcal{O}_K(V, \mathrm{Fin}(k + 1))$ and a $k$-dimensional hyperplane $W \le V$,
`Orientation.transverse` defines the outward-first transverse orientation
$\partial_{W, v}(o) \in \mathcal{O}_K(W, \mathrm{Fin}\,k)$ along $v \in V \setminus W$. This
module develops unit scaling, open half-space invariance, defining-form criteria, the canonical
positive-side kernel orientation `PaperLib.Orientation.kerDual`, the $(-1)^k$ trailing-normal
Koszul sign comparing `PaperLib.Orientation.kerDual` with `Orientation.shortExactLeft`, and
iterated transverse orientation anticommutation on codimension-two corners.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Orientation.kerDual`: canonical positive-side orientation $\partial_\varphi(o)$ of
  $\ker \varphi$ ($\varphi \neq 0$) induced by an orientation $o$ of $V$.
* `PaperLib.Submodule.comapSubtypeEquivInfLeft`,
  `PaperLib.Submodule.comapSubtypeEquivInfRight`: canonical $R$-linear equivalences identifying
  $H_2.\mathrm{comap}\,H_1.\mathrm{subtype}$ and $H_1.\mathrm{comap}\,H_2.\mathrm{subtype}$ with
  $H_1 \cap H_2$.

## Main results

* `PaperLib.Orientation.transverse_units_smul_vec`,
  `PaperLib.Orientation.transverse_units_smul_add`,
  `PaperLib.Orientation.transverse_smul_add_of_pos`, `PaperLib.Orientation.transverse_smul_of_pos`,
  `PaperLib.Orientation.transverse_neg_vec`, `PaperLib.Orientation.transverse_smul_add_of_neg`,
  `PaperLib.Orientation.transverse_smul_of_neg`: unit-scaling and open half-space laws.
* `PaperLib.LinearMap.finrank_ker_of_dual_ne_zero`,
  `PaperLib.Orientation.transverse_eq_transverse_iff_mul_pos`,
  `PaperLib.Orientation.transverse_eq_neg_transverse_iff_mul_neg`: defining-form half-space
  criteria.
* `PaperLib.Orientation.kerDual_eq_transverse_of_pos`,
  `PaperLib.Orientation.kerDual_eq_neg_transverse_of_neg`,
  `PaperLib.Orientation.kerDual_eq_orientation_iff`: half-space characterizations of
  `PaperLib.Orientation.kerDual`.
* `PaperLib.Orientation.kerDual_neg`, `PaperLib.Orientation.kerDual_units_smul`,
  `PaperLib.Orientation.map_kerDual_units_smul`, `PaperLib.Orientation.map_kerDual_smul`,
  `PaperLib.Orientation.map_kerDual_smul_of_pos`,
  `PaperLib.Orientation.map_kerDual_smul_of_neg`, `PaperLib.Orientation.map_kerDual_neg_form`:
  ambient and functional scaling/negation laws.
* `PaperLib.Orientation.transverse_eq_orientation_iff_snoc`,
  `PaperLib.Orientation.kerDual_eq_shortExactLeft`: $(-1)^k$ trailing-normal Koszul sign and
  comparison with `Orientation.shortExactLeft`.
* `PaperLib.Orientation.map_transverse_transverse_corner_anticomm`: codimension-two corner
  anticommutation for iterated outward-first transverse orientations.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  Sections 2, 7; Ch. III, Section 8, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. III, Section 2; Ch.
  XIII, Section 4, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [J. M. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), Graduate Texts in Mathematics
  218, Ch. 15–16 (Orientations and Boundary Orientations), doi:10.1007/978-1-4419-9982-5.

## Tags

orientation, hyperplane, half-space, linear functional, Koszul sign, corner anticommutation
-/

public section

open Module

namespace PaperLib

/-! ### Defining-Functional Dimension Helper -/

namespace LinearMap

/-- Over a division ring $K$, if $\dim_K V = k + 1$ and $\varphi \in V^*$ is a nonzero linear
functional on $V$, then $\dim_K(\ker \varphi) = k$. -/
theorem finrank_ker_of_dual_ne_zero {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {k : ℕ} {φ : Module.Dual K V} (hV : finrank K V = k + 1) (hφ : φ ≠ 0) :
    finrank K (_root_.LinearMap.ker φ) = k := by
  have : FiniteDimensional K V := .of_finrank_eq_succ hV
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  omega

end LinearMap

/-! ### Unit Scaling, Open Half-Space Invariance, and Defining-Form Criterion -/

namespace Orientation

section HalfSpace

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] {k : ℕ} {W : _root_.Submodule K V} {v : V}

/-- Scaling the transverse vector $v \notin W$ by a unit $u \in K^\times$ scales the induced
outward-first hyperplane orientation `Orientation.transverse` by $u$. -/
theorem transverse_units_smul_vec (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) (hW : finrank K W = k) (hv : v ∉ W) (u : Kˣ) :
    o.transverse hV hW ((W.smul_mem_iff' u).not.mpr hv) = u • o.transverse hV hW hv := by
  have : FiniteDimensional K V := .of_finrank_eq_succ hV
  let b := finBasisOfFinrankEq K W hW
  let c := Basis.mkFinConsOfNotMem v b hv hV
  have hc : ⇑c = Fin.cons v (W.subtype ∘ b) := Basis.coe_mkFinConsOfNotMem v b hv hV
  let cu := c.unitsSMul (Function.update 1 0 u)
  have hcu : ⇑cu = Fin.cons (u • v) (W.subtype ∘ b) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.cons_zero]
      change (c.unitsSMul (Function.update 1 0 u)) 0 = u • v
      rw [Basis.unitsSMul_apply, Function.update_self]
      have hc0 := congrFun hc 0
      rw [Fin.cons_zero] at hc0
      rw [hc0]
    · rw [Fin.cons_succ]
      change (c.unitsSMul (Function.update 1 0 u)) j.succ = W.subtype (b j)
      rw [Basis.unitsSMul_apply, Function.update_of_ne (Fin.succ_ne_zero j), Pi.one_apply,
        one_smul]
      have hcj := congrFun hc j.succ
      rwa [Fin.cons_succ] at hcj
  have horient : cu.orientation = u • c.orientation := by
    rw [c.orientation_unitsSMul, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp
  rw [b.eq_iff_eq_orientation_iff,
    o.transverse_eq_orientation_iff hV hW _ b cu hcu,
    horient, ← units_inv_smul, inv_smul_eq_iff,
    ← (u • o).transverse_eq_orientation_iff hV hW hv b c hc,
    o.transverse_units_smul]

/-- Scaling the transverse vector $v \notin W$ by a unit $u \in K^\times$ and translating by any
$w \in W$ multiplies the induced hyperplane orientation `Orientation.transverse` by $u$:
$\partial_{W, u \cdot v + w}(o) = u \cdot \partial_{W, v}(o)$. -/
theorem transverse_units_smul_add (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) (hW : finrank K W = k) (hv : v ∉ W) (u : Kˣ) {w : V}
    (hw : w ∈ W) :
    o.transverse hV hW ((W.add_mem_iff_left hw).not.mpr ((W.smul_mem_iff' u).not.mpr hv)) =
      u • o.transverse hV hW hv := by
  rw [o.transverse_congr hV hW ((W.smul_mem_iff' u).not.mpr hv) _ (by simpa using hw),
    transverse_units_smul_vec o hV hW hv u]

/-- Open positive half-space invariance: scaling a transverse vector $v \notin W$ by $c > 0$ and
translating by $w \in W$ leaves `Orientation.transverse` unchanged. -/
theorem transverse_smul_add_of_pos (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) (hW : finrank K W = k) (hv : v ∉ W) {c : K} (hc : 0 < c)
    {w : V} (hw : w ∈ W) :
    o.transverse hV hW ((W.add_mem_iff_left hw).not.mpr ((W.smul_mem_iff hc.ne').not.mpr hv)) =
      o.transverse hV hW hv := by
  have hcongr :
      o.transverse hV hW
          ((W.add_mem_iff_left hw).not.mpr ((W.smul_mem_iff hc.ne').not.mpr hv)) =
        o.transverse hV hW
          ((W.add_mem_iff_left hw).not.mpr
            ((W.smul_mem_iff' (Units.mk0 c hc.ne')).not.mpr hv)) :=
    o.transverse_congr hV hW _ _ (by simp)
  rw [hcongr, transverse_units_smul_add o hV hW hv (Units.mk0 c hc.ne') hw,
    Module.Ray.units_smul_of_pos _ (by simpa using hc)]

/-- Scaling a transverse vector $v \notin W$ by a strictly positive scalar $c > 0$ leaves
`Orientation.transverse` unchanged. -/
theorem transverse_smul_of_pos (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) (hW : finrank K W = k) (hv : v ∉ W) {c : K} (hc : 0 < c) :
    o.transverse hV hW ((W.smul_mem_iff hc.ne').not.mpr hv) = o.transverse hV hW hv := by
  have hcongr : o.transverse hV hW ((W.smul_mem_iff hc.ne').not.mpr hv) =
      o.transverse hV hW ((W.smul_mem_iff' (Units.mk0 c hc.ne')).not.mpr hv) :=
    o.transverse_congr hV hW _ _ (by simp)
  rw [hcongr, transverse_units_smul_vec o hV hW hv (Units.mk0 c hc.ne'),
    Module.Ray.units_smul_of_pos _ (by simpa using hc)]

/-- Reversing the transverse vector ($v \mapsto -v$) negates the induced hyperplane orientation:
$\partial_{W, -v}(o) = -\partial_{W, v}(o)$. -/
theorem transverse_neg_vec (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) (hW : finrank K W = k) (hv : v ∉ W) :
    o.transverse hV hW (W.neg_mem_iff.not.mpr hv) = -o.transverse hV hW hv := by
  have hcongr : o.transverse hV hW (W.neg_mem_iff.not.mpr hv) =
      o.transverse hV hW ((W.smul_mem_iff' (-1 : Kˣ)).not.mpr hv) :=
    o.transverse_congr hV hW _ _ (by simp)
  rw [hcongr, transverse_units_smul_vec o hV hW hv (-1 : Kˣ), Module.Ray.neg_units_smul, one_smul]

/-- Open negative half-space reversal: scaling a transverse vector $v \notin W$ by $c < 0$ and
translating by $w \in W$ negates `Orientation.transverse`. -/
theorem transverse_smul_add_of_neg (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) (hW : finrank K W = k) (hv : v ∉ W) {c : K} (hc : c < 0)
    {w : V} (hw : w ∈ W) :
    o.transverse hV hW ((W.add_mem_iff_left hw).not.mpr ((W.smul_mem_iff hc.ne).not.mpr hv)) =
      -o.transverse hV hW hv := by
  have hcongr :
      o.transverse hV hW
          ((W.add_mem_iff_left hw).not.mpr ((W.smul_mem_iff hc.ne).not.mpr hv)) =
        o.transverse hV hW
          ((W.add_mem_iff_left hw).not.mpr
            ((W.smul_mem_iff' (Units.mk0 c hc.ne)).not.mpr hv)) :=
    o.transverse_congr hV hW _ _ (by simp)
  rw [hcongr, transverse_units_smul_add o hV hW hv (Units.mk0 c hc.ne) hw,
    Module.Ray.units_smul_of_neg _ (by simpa using hc)]

/-- Scaling a transverse vector $v \notin W$ by a strictly negative scalar $c < 0$ negates
`Orientation.transverse`. -/
theorem transverse_smul_of_neg (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) (hW : finrank K W = k) (hv : v ∉ W) {c : K} (hc : c < 0) :
    o.transverse hV hW ((W.smul_mem_iff hc.ne).not.mpr hv) = -o.transverse hV hW hv := by
  have hcongr : o.transverse hV hW ((W.smul_mem_iff hc.ne).not.mpr hv) =
      o.transverse hV hW ((W.smul_mem_iff' (Units.mk0 c hc.ne)).not.mpr hv) :=
    o.transverse_congr hV hW _ _ (by simp)
  rw [hcongr, transverse_units_smul_vec o hV hW hv (Units.mk0 c hc.ne),
    Module.Ray.units_smul_of_neg _ (by simpa using hc)]

/-- **Two-vector half-space criterion (same side)**: if $\varphi \in V^* \setminus \{0\}$ vanishes
on the $k$-dimensional hyperplane $W \le V$ inside $(k + 1)$-dimensional $V$, then two vectors
$v, v' \in V \setminus W$ induce the same hyperplane orientation if and only if
$0 < \varphi(v)\,\varphi(v')$. -/
theorem transverse_eq_transverse_iff_mul_pos (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) (hW : finrank K W = k) {φ : Module.Dual K V}
    (hWφ : W ≤ _root_.LinearMap.ker φ) (hφ : φ ≠ 0) {v' : V} (hv : v ∉ W) (hv' : v' ∉ W) :
    o.transverse hV hW hv = o.transverse hV hW hv' ↔ 0 < φ v * φ v' := by
  have hker : _root_.LinearMap.ker φ = W :=
    Module.Dual.ker_eq_of_le_of_finrank_add_one φ hφ hWφ (by omega)
  have hφv : φ v ≠ 0 := by rwa [ne_eq, ← _root_.LinearMap.mem_ker, hker]
  have hφv' : φ v' ≠ 0 := by rwa [ne_eq, ← _root_.LinearMap.mem_ker, hker]
  let u : Kˣ := Units.mk0 (φ v' / φ v) (div_ne_zero hφv' hφv)
  have hw : v' - u • v ∈ W := by
    rw [← hker, _root_.LinearMap.mem_ker, map_sub, Units.smul_def, map_smul, smul_eq_mul,
      Units.val_mk0, div_mul_cancel₀ _ hφv, sub_self]
  have hrel : o.transverse hV hW hv' = u • o.transverse hV hW hv := by
    have hcongr : o.transverse hV hW hv' =
        o.transverse hV hW
          ((W.add_mem_iff_left hw).not.mpr ((W.smul_mem_iff' u).not.mpr hv)) :=
      o.transverse_congr hV hW _ hv' (by rw [add_sub_cancel, sub_self]; exact W.zero_mem)
    rw [hcongr, transverse_units_smul_add o hV hW hv u hw]
  rw [hrel, eq_comm, units_smul_eq_self_iff, Units.val_mk0, div_pos_iff, mul_pos_iff]
  tauto

/-- **Two-vector half-space criterion (opposite sides)**: if $\varphi \in V^* \setminus \{0\}$
vanishes on the $k$-dimensional hyperplane $W \le V$ inside $(k + 1)$-dimensional $V$, then two
vectors $v, v' \in V \setminus W$ induce opposite hyperplane orientations if and only if
$\varphi(v)\,\varphi(v') < 0$. -/
theorem transverse_eq_neg_transverse_iff_mul_neg (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) (hW : finrank K W = k) {φ : Module.Dual K V}
    (hWφ : W ≤ _root_.LinearMap.ker φ) (hφ : φ ≠ 0) {v' : V} (hv : v ∉ W) (hv' : v' ∉ W) :
    o.transverse hV hW hv = -o.transverse hV hW hv' ↔ φ v * φ v' < 0 := by
  have : FiniteDimensional K V := .of_finrank_eq_succ hV
  have hker : _root_.LinearMap.ker φ = W :=
    Module.Dual.ker_eq_of_le_of_finrank_add_one φ hφ hWφ (by omega)
  have hφv : φ v ≠ 0 := by rwa [ne_eq, ← _root_.LinearMap.mem_ker, hker]
  have hφv' : φ v' ≠ 0 := by rwa [ne_eq, ← _root_.LinearMap.mem_ker, hker]
  rw [← _root_.Orientation.ne_iff_eq_neg _ _ (by rw [Fintype.card_fin, hW]), ne_eq,
    transverse_eq_transverse_iff_mul_pos o hV hW hWφ hφ hv hv', not_lt, le_iff_lt_or_eq]
  simp [mul_ne_zero hφv hφv']

end HalfSpace

/-! ### Canonical Orientation of the Kernel of a Nonzero Linear Form -/

section KerDual

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] {k : ℕ}

private theorem kerDualUnitVec_notMem {φ : Module.Dual K V} (hφ : φ ≠ 0) :
    (_root_.LinearMap.surjective hφ 1).choose ∉ _root_.LinearMap.ker φ := by
  rw [_root_.LinearMap.mem_ker, (_root_.LinearMap.surjective hφ 1).choose_spec]
  exact one_ne_zero

/-- The canonical *positive-side kernel orientation* $\partial_\varphi(o)$ of $\ker \varphi$
induced by an orientation $o$ of a $(k + 1)$-dimensional $K$-vector space $V$ and a nonzero linear
form $\varphi \in V^* \setminus \{0\}$, defined as the outward-first transverse orientation along a
vector $v \in V$ satisfying $\varphi(v) = 1 > 0$. -/
noncomputable def kerDual (o : _root_.Orientation K V (Fin (k + 1))) (hV : finrank K V = k + 1)
    {φ : Module.Dual K V} (hφ : φ ≠ 0) : _root_.Orientation K (_root_.LinearMap.ker φ) (Fin k) :=
  o.transverse hV (LinearMap.finrank_ker_of_dual_ne_zero hV hφ) (kerDualUnitVec_notMem hφ)

/-- For *every* vector $v \in V$ in the open positive half-space $\varphi(v) > 0$,
`PaperLib.Orientation.kerDual` coincides with the transverse orientation
$\partial_{\ker \varphi, v}(o)$. -/
theorem kerDual_eq_transverse_of_pos (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) {φ : Module.Dual K V} (hφ : φ ≠ 0) {v : V} (hv : 0 < φ v)
    (hv_notMem : v ∉ _root_.LinearMap.ker φ := _root_.LinearMap.mem_ker.not.mpr hv.ne') :
    kerDual o hV hφ =
      o.transverse hV (LinearMap.finrank_ker_of_dual_ne_zero hV hφ) hv_notMem := by
  rw [kerDual, transverse_eq_transverse_iff_mul_pos o hV _ le_rfl hφ]
  simpa [(_root_.LinearMap.surjective hφ 1).choose_spec] using hv

/-- For *every* vector $v \in V$ in the open negative half-space $\varphi(v) < 0$,
`PaperLib.Orientation.kerDual` equals $-\partial_{\ker \varphi, v}(o)$. -/
theorem kerDual_eq_neg_transverse_of_neg (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) {φ : Module.Dual K V} (hφ : φ ≠ 0) {v : V} (hv : φ v < 0)
    (hv_notMem : v ∉ _root_.LinearMap.ker φ := _root_.LinearMap.mem_ker.not.mpr hv.ne) :
    kerDual o hV hφ =
      -o.transverse hV (LinearMap.finrank_ker_of_dual_ne_zero hV hφ) hv_notMem := by
  rw [kerDual, transverse_eq_neg_transverse_iff_mul_neg o hV _ le_rfl hφ]
  simpa [(_root_.LinearMap.surjective hφ 1).choose_spec] using hv

/-- Characterization of `PaperLib.Orientation.kerDual` on bases: for any vector $v \in V$ with
$\varphi(v) > 0$, a basis $b$ of $\ker \varphi$ has orientation `kerDual o hV hφ` if and only if
the prepended basis $(v, b_0, \dots, b_{k-1})$ of $V$ has orientation $o$. -/
theorem kerDual_eq_orientation_iff (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) {φ : Module.Dual K V} (hφ : φ ≠ 0) {v : V} (hv : 0 < φ v)
    (b : Basis (Fin k) K (_root_.LinearMap.ker φ)) (c : Basis (Fin (k + 1)) K V)
    (hc : ⇑c = Fin.cons v ((_root_.LinearMap.ker φ).subtype ∘ b)) :
    kerDual o hV hφ = b.orientation ↔ c.orientation = o := by
  rw [kerDual_eq_transverse_of_pos o hV hφ hv (_root_.LinearMap.mem_ker.not.mpr hv.ne'),
    o.transverse_eq_orientation_iff hV _ _ b c hc]

/-! ### Functional Scaling, Negation, Trailing-Normal Koszul Sign, and Exact Comparison -/

/-- Reversing the ambient orientation $o$ of $V$ negates `PaperLib.Orientation.kerDual`. -/
@[simp, grind =]
theorem kerDual_neg (o : _root_.Orientation K V (Fin (k + 1))) (hV : finrank K V = k + 1)
    {φ : Module.Dual K V} (hφ : φ ≠ 0) :
    kerDual (-o) hV hφ = -kerDual o hV hφ := by
  rw [kerDual, kerDual, _root_.Orientation.transverse_neg]

/-- Scaling the ambient orientation $o$ of $V$ by a unit $u \in K^\times$ scales
`PaperLib.Orientation.kerDual` by $u$. -/
@[simp, grind =]
theorem kerDual_units_smul (o : _root_.Orientation K V (Fin (k + 1))) (hV : finrank K V = k + 1)
    {φ : Module.Dual K V} (hφ : φ ≠ 0) (u : Kˣ) :
    kerDual (u • o) hV hφ = u • kerDual o hV hφ := by
  rw [kerDual, kerDual, _root_.Orientation.transverse_units_smul]

private lemma map_ofEq_transverse {W₁ W₂ : _root_.Submodule K V} (hW : W₁ = W₂) {v : V}
    (o : _root_.Orientation K V (Fin (k + 1))) (hV : finrank K V = k + 1)
    (hW₁ : finrank K W₁ = k) (hW₂ : finrank K W₂ = k) (hv₁ : v ∉ W₁) (hv₂ : v ∉ W₂) :
    _root_.Orientation.map (Fin k) (LinearEquiv.ofEq W₁ W₂ hW) (o.transverse hV hW₁ hv₁) =
      o.transverse hV hW₂ hv₂ := by
  subst hW
  simp

/-- Scaling a nonzero linear form $\varphi \in V^*$ by a unit $u \in K^\times$ and transporting
`PaperLib.Orientation.kerDual` along $\ker(u \cdot \varphi) = \ker \varphi$ multiplies
`kerDual o hV hφ` by $u$ (since $u$ and $u^{-1}$ share the same strict sign in $K$). -/
theorem map_kerDual_units_smul (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) {φ : Module.Dual K V} (hφ : φ ≠ 0) (u : Kˣ) :
    _root_.Orientation.map (Fin k)
        (LinearEquiv.ofEq (_root_.LinearMap.ker ((u : K) • φ)) (_root_.LinearMap.ker φ)
          (_root_.LinearMap.ker_smul φ (u : K) u.ne_zero))
        (kerDual o hV (smul_ne_zero u.ne_zero hφ)) =
      u • kerDual o hV hφ := by
  obtain ⟨v, hv⟩ := _root_.LinearMap.surjective hφ 1
  have hv_pos : 0 < φ v := hv ▸ zero_lt_one
  have hv_notMem : v ∉ _root_.LinearMap.ker φ := _root_.LinearMap.mem_ker.not.mpr hv_pos.ne'
  have huv_pos : 0 < ((u : K) • φ) (u⁻¹ • v) := by simp [Units.smul_def, hv]
  rw [kerDual_eq_transverse_of_pos o hV (smul_ne_zero u.ne_zero hφ) huv_pos,
    map_ofEq_transverse (_root_.LinearMap.ker_smul φ (u : K) u.ne_zero) o hV _
      (LinearMap.finrank_ker_of_dual_ne_zero hV hφ) _
      (((_root_.LinearMap.ker φ).smul_mem_iff' u⁻¹).not.mpr hv_notMem),
    transverse_units_smul_vec o hV (LinearMap.finrank_ker_of_dual_ne_zero hV hφ) hv_notMem u⁻¹,
    units_inv_smul, ← kerDual_eq_transverse_of_pos o hV hφ hv_pos hv_notMem]

/-- Scaling a nonzero linear form $\varphi \in V^*$ by a nonzero scalar $c \neq 0$ and transporting
`PaperLib.Orientation.kerDual` along $\ker(c \cdot \varphi) = \ker \varphi$ multiplies
`kerDual o hV hφ` by `Units.mk0 c hc`. -/
@[simp, grind =]
theorem map_kerDual_smul (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) {φ : Module.Dual K V} (hφ : φ ≠ 0) {c : K} (hc : c ≠ 0) :
    _root_.Orientation.map (Fin k)
        (LinearEquiv.ofEq (_root_.LinearMap.ker (c • φ)) (_root_.LinearMap.ker φ)
          (_root_.LinearMap.ker_smul φ c hc))
        (kerDual o hV (smul_ne_zero hc hφ)) =
      Units.mk0 c hc • kerDual o hV hφ :=
  map_kerDual_units_smul o hV hφ (Units.mk0 c hc)

/-- Scaling $\varphi \in V^* \setminus \{0\}$ by a strictly positive scalar $c > 0$ preserves
`PaperLib.Orientation.kerDual` along $\ker(c \cdot \varphi) = \ker \varphi$. -/
theorem map_kerDual_smul_of_pos (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) {φ : Module.Dual K V} (hφ : φ ≠ 0) {c : K} (hc : 0 < c) :
    _root_.Orientation.map (Fin k)
        (LinearEquiv.ofEq (_root_.LinearMap.ker (c • φ)) (_root_.LinearMap.ker φ)
          (_root_.LinearMap.ker_smul φ c hc.ne'))
        (kerDual o hV (smul_ne_zero hc.ne' hφ)) =
      kerDual o hV hφ := by
  rw [map_kerDual_smul o hV hφ hc.ne', Module.Ray.units_smul_of_pos _ (by simpa using hc)]

/-- Scaling $\varphi \in V^* \setminus \{0\}$ by a strictly negative scalar $c < 0$ negates
`PaperLib.Orientation.kerDual` along $\ker(c \cdot \varphi) = \ker \varphi$. -/
theorem map_kerDual_smul_of_neg (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) {φ : Module.Dual K V} (hφ : φ ≠ 0) {c : K} (hc : c < 0) :
    _root_.Orientation.map (Fin k)
        (LinearEquiv.ofEq (_root_.LinearMap.ker (c • φ)) (_root_.LinearMap.ker φ)
          (_root_.LinearMap.ker_smul φ c hc.ne))
        (kerDual o hV (smul_ne_zero hc.ne hφ)) =
      -kerDual o hV hφ := by
  rw [map_kerDual_smul o hV hφ hc.ne, Module.Ray.units_smul_of_neg _ (by simpa using hc)]

/-- Negating a nonzero linear form ($\varphi \mapsto -\varphi$) negates
`PaperLib.Orientation.kerDual` along the canonical equality $\ker(-\varphi) = \ker \varphi$. -/
@[simp, grind =]
theorem map_kerDual_neg_form (o : _root_.Orientation K V (Fin (k + 1)))
    (hV : finrank K V = k + 1) {φ : Module.Dual K V} (hφ : φ ≠ 0) :
    _root_.Orientation.map (Fin k)
        (LinearEquiv.ofEq (_root_.LinearMap.ker (-φ)) (_root_.LinearMap.ker φ)
          (_root_.LinearMap.ker_neg φ))
        (kerDual o hV (neg_ne_zero.mpr hφ)) =
      -kerDual o hV hφ := by
  generalize_proofs h₁ h₂
  revert h₁ h₂
  rw [← neg_one_smul K φ]
  exact fun _ _ ↦ map_kerDual_smul_of_neg o hV hφ (neg_lt_zero.mpr zero_lt_one)

/-- **Trailing-normal versus outward-first Koszul sign**: for a $k$-dimensional hyperplane
$W \le V$, a vector $v \in V \setminus W$, a basis $b = (w_0, \dots, w_{k-1})$ of $W$, and a basis
$c_{\mathrm{last}} = (w_0, \dots, w_{k-1}, v)$ of $V$ placing $v$ *last* (`Fin.snoc`),
$\partial_{W, v}(o) = [b] \iff [c_{\mathrm{last}}] = (-1)^k \cdot o$. -/
theorem transverse_eq_orientation_iff_snoc {W : _root_.Submodule K V} {v : V}
    (o : _root_.Orientation K V (Fin (k + 1))) (hV : finrank K V = k + 1) (hW : finrank K W = k)
    (hv : v ∉ W) (b : Basis (Fin k) K W) (cLast : Basis (Fin (k + 1)) K V)
    (hcLast : ⇑cLast = Fin.snoc (W.subtype ∘ b) v) :
    o.transverse hV hW hv = b.orientation ↔ cLast.orientation = (-1 : Kˣ) ^ k • o := by
  let cFirst := Basis.mkFinConsOfNotMem v b hv hV
  have hcFirst : ⇑cFirst = Fin.cons v (W.subtype ∘ b) :=
    Basis.coe_mkFinConsOfNotMem v b hv hV
  have hreindex : cFirst.reindex (Fin.last k).cycleRange.symm = cLast := by
    refine Basis.eq_of_apply_eq fun i ↦ ?_
    rw [Basis.reindex_apply, Equiv.symm_symm, hcFirst, hcLast]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.cycleRange_self, Fin.cons_zero, Fin.snoc_last]
    · have hj : (Fin.last k).cycleRange j.castSucc = j.succ := by
        rw [Fin.cycleRange_of_lt (Fin.castSucc_lt_last j)]
        exact Fin.ext (Fin.val_add_one_of_lt (Fin.castSucc_lt_last j))
      rw [hj, Fin.cons_succ, Fin.snoc_castSucc]
  have hsign : cLast.orientation = (-1 : Kˣ) ^ k • cFirst.orientation := by
    rw [← hreindex, Basis.orientation_reindex, _root_.Orientation.reindex_perm,
      Equiv.Perm.sign_symm, Fin.sign_cycleRange, Fin.val_last]
    simp
  rw [o.transverse_eq_orientation_iff hV hW hv b cFirst hcFirst, hsign,
    ← units_inv_smul ((-1 : Kˣ) ^ k) cFirst.orientation, inv_smul_eq_iff, smul_smul,
    show (-1 : Kˣ) ^ k * (-1 : Kˣ) ^ k = 1 by rw [← mul_pow, neg_one_mul, neg_neg, one_pow],
    one_smul, eq_comm]

/-- **Comparison with short exact sequence subspace orientation**: along the short exact sequence
$0 \to \ker \varphi \to V \xrightarrow{\varphi} K \to 0$ with standard orientation
`Basis.singleton (Fin 1) K` on $K$, the outward-first kernel orientation `kerDual o hV hφ` differs
from the subspace-first orientation `Orientation.shortExactLeft` by the Koszul sign $(-1)^k$. -/
theorem kerDual_eq_shortExactLeft [FiniteDimensional K V]
    (o : _root_.Orientation K V (Fin (k + 1))) (hV : finrank K V = k + 1)
    {φ : Module.Dual K V} (hφ : φ ≠ 0) :
    kerDual o hV hφ =
      (-1 : Kˣ) ^ k •
        _root_.Orientation.shortExactLeft (_root_.LinearMap.ker φ).injective_subtype
          φ.exact_subtype_ker_map (_root_.LinearMap.surjective hφ)
          (LinearMap.finrank_ker_of_dual_ne_zero hV hφ) (finrank_self K) o
          (Basis.singleton (Fin 1) K).orientation := by
  obtain ⟨v, hv⟩ := _root_.LinearMap.surjective hφ 1
  have hv_notMem : v ∉ _root_.LinearMap.ker φ := by
    rw [_root_.LinearMap.mem_ker, hv]; exact one_ne_zero
  have hker : finrank K (_root_.LinearMap.ker φ) = k :=
    LinearMap.finrank_ker_of_dual_ne_zero hV hφ
  let b := finBasisOfFinrankEq K (_root_.LinearMap.ker φ) hker
  let e : Basis (Fin 1) K K := Basis.singleton (Fin 1) K
  let t : Fin 1 → V := fun _ ↦ v
  have ht : ∀ j, φ (t j) = e j := fun j ↦ by
    rw [Subsingleton.elim j 0, Basis.singleton_apply]
    exact hv
  let B := (Basis.ofExactLift (_root_.LinearMap.ker φ).injective_subtype φ.exact_subtype_ker_map
    b e t ht).reindex finSumFinEquiv
  have hB₁ : ∀ i : Fin k, B (Fin.castAdd 1 i) = (_root_.LinearMap.ker φ).subtype (b i) :=
    fun i ↦ by simp [B]
  have hB₂ : ∀ j : Fin 1, φ (B (Fin.natAdd k j)) = e j := fun j ↦ by
    simp [B, ht]
  have hB_snoc : ⇑B = Fin.snoc ((_root_.LinearMap.ker φ).subtype ∘ b) v := by
    rw [Basis.coe_reindex_ofExactLift]
    exact Fin.append_right_eq_snoc ((_root_.LinearMap.ker φ).subtype ∘ b) t
  have hshort :
      _root_.Orientation.shortExact (_root_.LinearMap.ker φ).injective_subtype
          φ.exact_subtype_ker_map (_root_.LinearMap.surjective hφ) b.orientation e.orientation
          hker (finrank_self K) =
        B.orientation :=
    _root_.Orientation.shortExact_basis_orientation _ _ _ hker (finrank_self K) b e B hB₁ hB₂
  rw [kerDual_eq_transverse_of_pos o hV hφ (hv ▸ zero_lt_one) hv_notMem,
    b.eq_iff_eq_orientation_iff,
    transverse_eq_orientation_iff_snoc o hV hker hv_notMem b B hB_snoc,
    ← units_inv_smul ((-1 : Kˣ) ^ k) (_root_.Orientation.shortExactLeft _ _ _ _ _ _ _),
    inv_smul_eq_iff, _root_.Orientation.shortExactLeft_eq_iff,
    _root_.Orientation.shortExact_units_smul_left, hshort,
    ← units_inv_smul ((-1 : Kˣ) ^ k) B.orientation, inv_smul_eq_iff, eq_comm]

/-- Concrete $k = 1$ witness on $\mathbb{Q} \times \mathbb{Q}$ exhibiting a nontrivial kernel
$\ker \varphi$ where the outward-first orientation `PaperLib.Orientation.kerDual` and the
subspace-first orientation `Orientation.shortExactLeft` are opposite and distinct rays. -/
private theorem exists_kerDual_eq_neg_shortExactLeft :
    ∃ (φ : Module.Dual ℚ (ℚ × ℚ)) (hφ : φ ≠ 0) (hV : finrank ℚ (ℚ × ℚ) = 1 + 1)
      (o : _root_.Orientation ℚ (ℚ × ℚ) (Fin 2)),
      Nontrivial (_root_.LinearMap.ker φ) ∧
      kerDual o hV hφ =
        -_root_.Orientation.shortExactLeft (_root_.LinearMap.ker φ).injective_subtype
          φ.exact_subtype_ker_map (_root_.LinearMap.surjective hφ)
          (LinearMap.finrank_ker_of_dual_ne_zero hV hφ)
          (finrank_self ℚ) o (Basis.singleton (Fin 1) ℚ).orientation ∧
      kerDual o hV hφ ≠
        _root_.Orientation.shortExactLeft (_root_.LinearMap.ker φ).injective_subtype
          φ.exact_subtype_ker_map (_root_.LinearMap.surjective hφ)
          (LinearMap.finrank_ker_of_dual_ne_zero hV hφ)
          (finrank_self ℚ) o (Basis.singleton (Fin 1) ℚ).orientation := by
  let φ : Module.Dual ℚ (ℚ × ℚ) := _root_.LinearMap.snd ℚ ℚ ℚ
  have hφ : φ ≠ 0 := fun h ↦
    one_ne_zero (α := ℚ) (by simpa [φ] using _root_.LinearMap.congr_fun h ((0 : ℚ), (1 : ℚ)))
  have hV : finrank ℚ (ℚ × ℚ) = 1 + 1 := by simp
  have hker : finrank ℚ (_root_.LinearMap.ker φ) = 1 :=
    LinearMap.finrank_ker_of_dual_ne_zero hV hφ
  let o : _root_.Orientation ℚ (ℚ × ℚ) (Fin 2) := (Basis.finTwoProd ℚ).orientation
  have heq : kerDual o hV hφ =
      -_root_.Orientation.shortExactLeft (_root_.LinearMap.ker φ).injective_subtype
        φ.exact_subtype_ker_map (_root_.LinearMap.surjective hφ) hker (finrank_self ℚ) o
        (Basis.singleton (Fin 1) ℚ).orientation := by
    rw [kerDual_eq_shortExactLeft o hV hφ, pow_one, Module.Ray.neg_units_smul, one_smul]
  refine ⟨φ, hφ, hV, o, Module.nontrivial_of_finrank_eq_succ hker, heq, ?_⟩
  rw [heq]
  exact (Module.Ray.ne_neg_self _).symm

end KerDual

end Orientation

/-! ### Canonical Corner Equivalences and Codimension-Two Corner Anticommutation -/

namespace Submodule

section CornerEquiv

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Canonical $R$-linear equivalence identifying $H_2$ pulled back to $H_1$
(`H₂.comap H₁.subtype`) with the intersection corner $H_1 \cap H_2$. -/
@[expose]
def comapSubtypeEquivInfLeft (H₁ H₂ : _root_.Submodule R V) :
    ↥(H₂.comap H₁.subtype) ≃ₗ[R] ↥(H₁ ⊓ H₂) :=
  LinearEquiv.ofEq (H₂.comap H₁.subtype) ((H₁ ⊓ H₂).comap H₁.subtype)
      (by rw [_root_.Submodule.comap_inf, _root_.Submodule.comap_subtype_self, top_inf_eq]) ≪≫ₗ
    _root_.Submodule.comapSubtypeEquivOfLe (inf_le_left : H₁ ⊓ H₂ ≤ H₁)

/-- Coercion to `V` of `PaperLib.Submodule.comapSubtypeEquivInfLeft H₁ H₂ x`. -/
@[grind =]
theorem coe_comapSubtypeEquivInfLeft_apply (H₁ H₂ : _root_.Submodule R V)
    (x : ↥(H₂.comap H₁.subtype)) :
    (comapSubtypeEquivInfLeft H₁ H₂ x : V) = x.1.1 :=
  rfl

/-- Evaluating `PaperLib.Submodule.comapSubtypeEquivInfLeft H₁ H₂` sends `x` to the corresponding
element of `↥(H₁ ⊓ H₂)`. -/
@[simp, grind =]
theorem comapSubtypeEquivInfLeft_apply (H₁ H₂ : _root_.Submodule R V)
    (x : ↥(H₂.comap H₁.subtype)) :
    comapSubtypeEquivInfLeft H₁ H₂ x = ⟨x.1.1, x.1.2, x.2⟩ :=
  rfl

/-- Evaluating `(PaperLib.Submodule.comapSubtypeEquivInfLeft H₁ H₂).symm` sends `x` to the
corresponding element of `↥(H₂.comap H₁.subtype)`. -/
@[simp, grind =]
theorem comapSubtypeEquivInfLeft_symm_apply (H₁ H₂ : _root_.Submodule R V)
    (x : ↥(H₁ ⊓ H₂)) :
    (comapSubtypeEquivInfLeft H₁ H₂).symm x = ⟨⟨x.1, x.2.1⟩, x.2.2⟩ :=
  rfl

/-- Canonical $R$-linear equivalence identifying $H_1$ pulled back to $H_2$
(`H₁.comap H₂.subtype`) with the intersection corner $H_1 \cap H_2$. -/
@[expose]
def comapSubtypeEquivInfRight (H₁ H₂ : _root_.Submodule R V) :
    ↥(H₁.comap H₂.subtype) ≃ₗ[R] ↥(H₁ ⊓ H₂) :=
  LinearEquiv.ofEq (H₁.comap H₂.subtype) ((H₁ ⊓ H₂).comap H₂.subtype)
      (by rw [_root_.Submodule.comap_inf, _root_.Submodule.comap_subtype_self, inf_top_eq]) ≪≫ₗ
    _root_.Submodule.comapSubtypeEquivOfLe (inf_le_right : H₁ ⊓ H₂ ≤ H₂)

/-- Coercion to `V` of `PaperLib.Submodule.comapSubtypeEquivInfRight H₁ H₂ x`. -/
@[grind =]
theorem coe_comapSubtypeEquivInfRight_apply (H₁ H₂ : _root_.Submodule R V)
    (x : ↥(H₁.comap H₂.subtype)) :
    (comapSubtypeEquivInfRight H₁ H₂ x : V) = x.1.1 :=
  rfl

/-- Evaluating `PaperLib.Submodule.comapSubtypeEquivInfRight H₁ H₂` sends `x` to the corresponding
element of `↥(H₁ ⊓ H₂)`. -/
@[simp, grind =]
theorem comapSubtypeEquivInfRight_apply (H₁ H₂ : _root_.Submodule R V)
    (x : ↥(H₁.comap H₂.subtype)) :
    comapSubtypeEquivInfRight H₁ H₂ x = ⟨x.1.1, x.2, x.1.2⟩ :=
  rfl

/-- Evaluating `(PaperLib.Submodule.comapSubtypeEquivInfRight H₁ H₂).symm` sends `x` to the
corresponding element of `↥(H₁.comap H₂.subtype)`. -/
@[simp, grind =]
theorem comapSubtypeEquivInfRight_symm_apply (H₁ H₂ : _root_.Submodule R V)
    (x : ↥(H₁ ⊓ H₂)) :
    (comapSubtypeEquivInfRight H₁ H₂).symm x = ⟨⟨x.1, x.2.2⟩, x.2.1⟩ :=
  rfl

end CornerEquiv

end Submodule

namespace Orientation

section CornerAnticomm

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] {k : ℕ}

private lemma map_transverse_transverse_eq_iff
    (o : _root_.Orientation K V (Fin (k + 2))) (hV : finrank K V = k + 2)
    {H C : _root_.Submodule K V} {CH : _root_.Submodule K H} (α : CH ≃ₗ[K] C)
    (hH : finrank K H = k + 1) (hCH : finrank K CH = k)
    {v : V} {w : H} (hv : v ∉ H) (hw : w ∉ CH)
    (bC : Basis (Fin k) K C) :
    _root_.Orientation.map (Fin k) α ((o.transverse hV hH hv).transverse hH hCH hw) =
        bC.orientation ↔
      (Basis.mkFinConsOfNotMem v
        (Basis.mkFinConsOfNotMem w (bC.map α.symm) hw hH) hv hV).orientation = o := by
  let bCH := bC.map α.symm
  let bH := Basis.mkFinConsOfNotMem w bCH hw hH
  let B := Basis.mkFinConsOfNotMem v bH hv hV
  have hbCH : _root_.Orientation.map (Fin k) α bCH.orientation = bC.orientation := by
    rw [bC.orientation_map, ← _root_.Orientation.map_symm, Equiv.apply_symm_apply]
  rw [← hbCH, (_root_.Orientation.map (Fin k) α).injective.eq_iff,
    _root_.Orientation.transverse_eq_orientation_iff _ hH hCH hw bCH bH
      (Basis.coe_mkFinConsOfNotMem _ _ _ _),
    eq_comm,
    _root_.Orientation.transverse_eq_orientation_iff o hV hH hv bH B
      (Basis.coe_mkFinConsOfNotMem _ _ _ _)]

/-- **Iterated Transverse Orientation Anticommutation on Codimension-Two Corners**: let $V$ be a
$(k + 2)$-dimensional $K$-vector space oriented by $o$, let $H_1, H_2 \le V$ be
$(k + 1)$-dimensional hyperplanes meeting in a $k$-dimensional corner $C = H_1 \cap H_2$, and let
$v_1 \in H_2 \setminus H_1$ and $v_2 \in H_1 \setminus H_2$. Then the iterated outward-first
transverse orientation induced along $V \leadsto H_1 \leadsto C$ (first along $v_1$, then along
$v_2$) is the exact negation of the iterated outward-first transverse orientation induced along
$V \leadsto H_2 \leadsto C$ (first along $v_2$, then along $v_1$). -/
theorem map_transverse_transverse_corner_anticomm
    (o : _root_.Orientation K V (Fin (k + 2))) (hV : finrank K V = k + 2)
    {H₁ H₂ : _root_.Submodule K V} (hH₁ : finrank K H₁ = k + 1) (hH₂ : finrank K H₂ = k + 1)
    (hC : finrank K ↥(H₁ ⊓ H₂) = k) {v₁ v₂ : V}
    (hv₁₂ : v₁ ∈ H₂) (hv₁₁ : v₁ ∉ H₁) (hv₂₁ : v₂ ∈ H₁) (hv₂₂ : v₂ ∉ H₂)
    (hv₂' : (⟨v₂, hv₂₁⟩ : H₁) ∉ H₂.comap H₁.subtype := hv₂₂)
    (hv₁' : (⟨v₁, hv₁₂⟩ : H₂) ∉ H₁.comap H₂.subtype := hv₁₁) :
    _root_.Orientation.map (Fin k) (Submodule.comapSubtypeEquivInfLeft H₁ H₂)
        ((o.transverse hV hH₁ hv₁₁).transverse hH₁
          ((Submodule.comapSubtypeEquivInfLeft H₁ H₂).finrank_eq.trans hC) hv₂') =
      -_root_.Orientation.map (Fin k) (Submodule.comapSubtypeEquivInfRight H₁ H₂)
        ((o.transverse hV hH₂ hv₂₂).transverse hH₂
          ((Submodule.comapSubtypeEquivInfRight H₁ H₂).finrank_eq.trans hC) hv₁') := by
  have : FiniteDimensional K V := .of_finrank_eq_succ hV
  let α₁ := Submodule.comapSubtypeEquivInfLeft H₁ H₂
  let α₂ := Submodule.comapSubtypeEquivInfRight H₁ H₂
  have hC₁ : finrank K ↥(H₂.comap H₁.subtype) = k := α₁.finrank_eq.trans hC
  have hC₂ : finrank K ↥(H₁.comap H₂.subtype) = k := α₂.finrank_eq.trans hC
  let bC := finBasisOfFinrankEq K ↥(H₁ ⊓ H₂) hC
  let bC₁ := bC.map α₁.symm
  let bC₂ := bC.map α₂.symm
  let bH₁ := Basis.mkFinConsOfNotMem (⟨v₂, hv₂₁⟩ : H₁) bC₁ hv₂' hH₁
  let bH₂ := Basis.mkFinConsOfNotMem (⟨v₁, hv₁₂⟩ : H₂) bC₂ hv₁' hH₂
  let B₁₂ := Basis.mkFinConsOfNotMem v₁ bH₁ hv₁₁ hV
  let B₂₁ := Basis.mkFinConsOfNotMem v₂ bH₂ hv₂₂ hV
  -- Step 1: Comparing the two prepended bases `B₁₂ = (v₁, v₂, bC)` and `B₂₁ = (v₂, v₁, bC)`.
  have hswap : B₁₂.reindex (Equiv.swap (0 : Fin (k + 2)) 1) = B₂₁ := by
    refine Basis.eq_of_apply_eq fun i ↦ ?_
    rw [Basis.reindex_apply, Equiv.symm_swap]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Equiv.swap_apply_left]
      change B₁₂ (Fin.succ 0) = B₂₁ 0
      simp [B₁₂, B₂₁, bH₁]
    · refine Fin.cases ?_ (fun m ↦ ?_) j
      · change B₁₂ (Equiv.swap 0 1 1) = B₂₁ (Fin.succ 0)
        rw [Equiv.swap_apply_right]
        simp [B₁₂, B₂₁, bH₂]
      · have hm0 : m.succ.succ ≠ 0 := Fin.succ_ne_zero _
        have hm1 : m.succ.succ ≠ 1 := Fin.succ_succ_ne_one m
        rw [Equiv.swap_apply_of_ne_of_ne hm0 hm1]
        simp [B₁₂, B₂₁, bH₁, bH₂, bC₁, bC₂, α₁, α₂]
  have hB_neg : B₂₁.orientation = -B₁₂.orientation := by
    rw [← hswap, Basis.orientation_reindex, _root_.Orientation.reindex_perm,
      Equiv.Perm.sign_swap Fin.zero_ne_one]
    simp [Module.Ray.neg_units_smul]
  -- Step 2: Characterize both iterated corner orientations against `bC.orientation` and conclude.
  have h12 : _root_.Orientation.map (Fin k) α₁
      ((o.transverse hV hH₁ hv₁₁).transverse hH₁ hC₁ hv₂') = bC.orientation ↔
      B₁₂.orientation = o :=
    map_transverse_transverse_eq_iff o hV α₁ hH₁ hC₁ hv₁₁ hv₂' bC
  have h21 : _root_.Orientation.map (Fin k) α₂
      ((o.transverse hV hH₂ hv₂₂).transverse hH₂ hC₂ hv₁') = bC.orientation ↔
      B₂₁.orientation = o :=
    map_transverse_transverse_eq_iff o hV α₂ hH₂ hC₂ hv₂₂ hv₁' bC
  have hneg_iff (x : _root_.Orientation K ↥(H₁ ⊓ H₂) (Fin k)) :
      -x = bC.orientation ↔ ¬ (x = bC.orientation) := by
    rw [← ne_eq, bC.orientation_ne_iff_eq_neg, ← neg_inj, Module.Ray.neg_neg]
  rw [bC.eq_iff_eq_orientation_iff, h12, hneg_iff, h21, hB_neg,
    show (-B₁₂.orientation = o ↔ ¬ (B₁₂.orientation = o)) by
      rw [← ne_eq, eq_comm, ne_comm, B₁₂.orientation_ne_iff_eq_neg, ← neg_inj, Module.Ray.neg_neg,
        eq_comm],
    not_not]

/-- Concrete $k = 0$ witness on $V = \mathbb{Q} \times \mathbb{Q}$ with coordinate axes
$H_1 = \ker(\mathrm{snd}) = \mathbb{Q} \times \{0\}$,
$H_2 = \ker(\mathrm{fst}) = \{0\} \times \mathbb{Q}$, $v_1 = (0, 1)$, and $v_2 = (1, 0)$:
for every orientation $o$ of $\mathbb{Q} \times \mathbb{Q}$, the two iterated corner orientations on
$H_1 \cap H_2 = \{(0, 0)\}$ are opposite and distinct rays in
$\mathcal{O}_{\mathbb{Q}}(H_1 \cap H_2, \mathrm{Fin}\,0)$. -/
private theorem ratPlane_corner_transverse_anticomm (o : _root_.Orientation ℚ (ℚ × ℚ) (Fin 2)) :
    let H₁ : _root_.Submodule ℚ (ℚ × ℚ) := _root_.LinearMap.ker (_root_.LinearMap.snd ℚ ℚ ℚ)
    let H₂ : _root_.Submodule ℚ (ℚ × ℚ) := _root_.LinearMap.ker (_root_.LinearMap.fst ℚ ℚ ℚ)
    ∃ (hV : finrank ℚ (ℚ × ℚ) = 0 + 2) (hH₁ : finrank ℚ H₁ = 0 + 1)
      (hH₂ : finrank ℚ H₂ = 0 + 1) (hC : finrank ℚ ↥(H₁ ⊓ H₂) = 0)
      (hv₁₂ : ((0 : ℚ), (1 : ℚ)) ∈ H₂) (hv₁₁ : ((0 : ℚ), (1 : ℚ)) ∉ H₁)
      (hv₂₁ : ((1 : ℚ), (0 : ℚ)) ∈ H₁) (hv₂₂ : ((1 : ℚ), (0 : ℚ)) ∉ H₂),
      _root_.Orientation.map (Fin 0) (Submodule.comapSubtypeEquivInfLeft H₁ H₂)
          ((o.transverse hV hH₁ hv₁₁).transverse hH₁
            ((Submodule.comapSubtypeEquivInfLeft H₁ H₂).finrank_eq.trans hC)
            (v := ⟨((1 : ℚ), (0 : ℚ)), hv₂₁⟩) hv₂₂) =
        -_root_.Orientation.map (Fin 0) (Submodule.comapSubtypeEquivInfRight H₁ H₂)
          ((o.transverse hV hH₂ hv₂₂).transverse hH₂
            ((Submodule.comapSubtypeEquivInfRight H₁ H₂).finrank_eq.trans hC)
            (v := ⟨((0 : ℚ), (1 : ℚ)), hv₁₂⟩) hv₁₁) ∧
      _root_.Orientation.map (Fin 0) (Submodule.comapSubtypeEquivInfLeft H₁ H₂)
          ((o.transverse hV hH₁ hv₁₁).transverse hH₁
            ((Submodule.comapSubtypeEquivInfLeft H₁ H₂).finrank_eq.trans hC)
            (v := ⟨((1 : ℚ), (0 : ℚ)), hv₂₁⟩) hv₂₂) ≠
        _root_.Orientation.map (Fin 0) (Submodule.comapSubtypeEquivInfRight H₁ H₂)
          ((o.transverse hV hH₂ hv₂₂).transverse hH₂
            ((Submodule.comapSubtypeEquivInfRight H₁ H₂).finrank_eq.trans hC)
            (v := ⟨((0 : ℚ), (1 : ℚ)), hv₁₂⟩) hv₁₁) := by
  dsimp only
  let H₁ : _root_.Submodule ℚ (ℚ × ℚ) := _root_.LinearMap.ker (_root_.LinearMap.snd ℚ ℚ ℚ)
  let H₂ : _root_.Submodule ℚ (ℚ × ℚ) := _root_.LinearMap.ker (_root_.LinearMap.fst ℚ ℚ ℚ)
  have hφ₁ : (_root_.LinearMap.snd ℚ ℚ ℚ : Module.Dual ℚ (ℚ × ℚ)) ≠ 0 := fun h ↦
    one_ne_zero (α := ℚ) (by simpa using _root_.LinearMap.congr_fun h ((0 : ℚ), (1 : ℚ)))
  have hφ₂ : (_root_.LinearMap.fst ℚ ℚ ℚ : Module.Dual ℚ (ℚ × ℚ)) ≠ 0 := fun h ↦
    one_ne_zero (α := ℚ) (by simpa using _root_.LinearMap.congr_fun h ((1 : ℚ), (0 : ℚ)))
  have hV : finrank ℚ (ℚ × ℚ) = 0 + 2 := by simp
  have hH₁ : finrank ℚ H₁ = 0 + 1 := LinearMap.finrank_ker_of_dual_ne_zero (by simp) hφ₁
  have hH₂ : finrank ℚ H₂ = 0 + 1 := LinearMap.finrank_ker_of_dual_ne_zero (by simp) hφ₂
  have hbot : H₁ ⊓ H₂ = ⊥ := by
    ext ⟨x, y⟩
    simp [H₁, H₂, and_comm]
  have hC : finrank ℚ ↥(H₁ ⊓ H₂) = 0 := by rw [hbot, finrank_bot]
  have hv₁₂ : ((0 : ℚ), (1 : ℚ)) ∈ H₂ := by simp [H₂]
  have hv₁₁ : ((0 : ℚ), (1 : ℚ)) ∉ H₁ := by simp [H₁]
  have hv₂₁ : ((1 : ℚ), (0 : ℚ)) ∈ H₁ := by simp [H₁]
  have hv₂₂ : ((1 : ℚ), (0 : ℚ)) ∉ H₂ := by simp [H₂]
  have hanti :=
    map_transverse_transverse_corner_anticomm o hV hH₁ hH₂ hC hv₁₂ hv₁₁ hv₂₁ hv₂₂
  refine ⟨hV, hH₁, hH₂, hC, hv₁₂, hv₁₁, hv₂₁, hv₂₂, hanti, ?_⟩
  rw [hanti]
  exact (Module.Ray.ne_neg_self _).symm

/-- Concrete positive-dimension ($k = 1$) corner witness on $V = \mathbb{Q} \times \mathbb{Q} \times
\mathbb{Q}$ exhibiting two $2$-dimensional hyperplanes $H_1, H_2$ whose intersection corner
$H_1 \cap H_2$ is $1$-dimensional (`Nontrivial ↥(H₁ ⊓ H₂)`) and whose two iterated outward-first
corner orientations are opposite and distinct rays. -/
private theorem exists_nontrivial_corner_transverse_anticomm :
    ∃ (H₁ H₂ : _root_.Submodule ℚ (ℚ × ℚ × ℚ)) (o : _root_.Orientation ℚ (ℚ × ℚ × ℚ) (Fin 3))
      (hV : finrank ℚ (ℚ × ℚ × ℚ) = 1 + 2) (hH₁ : finrank ℚ H₁ = 1 + 1)
      (hH₂ : finrank ℚ H₂ = 1 + 1) (hC : finrank ℚ ↥(H₁ ⊓ H₂) = 1)
      (v₁ v₂ : ℚ × ℚ × ℚ) (hv₁₂ : v₁ ∈ H₂) (hv₁₁ : v₁ ∉ H₁)
      (hv₂₁ : v₂ ∈ H₁) (hv₂₂ : v₂ ∉ H₂),
      Nontrivial ↥(H₁ ⊓ H₂) ∧
      _root_.Orientation.map (Fin 1) (Submodule.comapSubtypeEquivInfLeft H₁ H₂)
          ((o.transverse hV hH₁ hv₁₁).transverse hH₁
            ((Submodule.comapSubtypeEquivInfLeft H₁ H₂).finrank_eq.trans hC)
            (v := ⟨v₂, hv₂₁⟩) hv₂₂) =
        -_root_.Orientation.map (Fin 1) (Submodule.comapSubtypeEquivInfRight H₁ H₂)
          ((o.transverse hV hH₂ hv₂₂).transverse hH₂
            ((Submodule.comapSubtypeEquivInfRight H₁ H₂).finrank_eq.trans hC)
            (v := ⟨v₁, hv₁₂⟩) hv₁₁) ∧
      _root_.Orientation.map (Fin 1) (Submodule.comapSubtypeEquivInfLeft H₁ H₂)
          ((o.transverse hV hH₁ hv₁₁).transverse hH₁
            ((Submodule.comapSubtypeEquivInfLeft H₁ H₂).finrank_eq.trans hC)
            (v := ⟨v₂, hv₂₁⟩) hv₂₂) ≠
        _root_.Orientation.map (Fin 1) (Submodule.comapSubtypeEquivInfRight H₁ H₂)
          ((o.transverse hV hH₂ hv₂₂).transverse hH₂
            ((Submodule.comapSubtypeEquivInfRight H₁ H₂).finrank_eq.trans hC)
            (v := ⟨v₁, hv₁₂⟩) hv₁₁) := by
  let φ₁ : Module.Dual ℚ (ℚ × ℚ × ℚ) :=
    (_root_.LinearMap.snd ℚ ℚ ℚ).comp (_root_.LinearMap.snd ℚ ℚ (ℚ × ℚ))
  let φ₂ : Module.Dual ℚ (ℚ × ℚ × ℚ) :=
    (_root_.LinearMap.fst ℚ ℚ ℚ).comp (_root_.LinearMap.snd ℚ ℚ (ℚ × ℚ))
  let H₁ : _root_.Submodule ℚ (ℚ × ℚ × ℚ) := _root_.LinearMap.ker φ₁
  let H₂ : _root_.Submodule ℚ (ℚ × ℚ × ℚ) := _root_.LinearMap.ker φ₂
  have hφ₁ : φ₁ ≠ 0 := fun h ↦
    one_ne_zero (α := ℚ)
      (by simpa [φ₁] using _root_.LinearMap.congr_fun h ((0 : ℚ), (0 : ℚ), (1 : ℚ)))
  have hφ₂ : φ₂ ≠ 0 := fun h ↦
    one_ne_zero (α := ℚ)
      (by simpa [φ₂] using _root_.LinearMap.congr_fun h ((0 : ℚ), (1 : ℚ), (0 : ℚ)))
  have hV : finrank ℚ (ℚ × ℚ × ℚ) = 1 + 2 := by simp
  have hH₁ : finrank ℚ H₁ = 1 + 1 := LinearMap.finrank_ker_of_dual_ne_zero hV hφ₁
  have hH₂ : finrank ℚ H₂ = 1 + 1 := LinearMap.finrank_ker_of_dual_ne_zero hV hφ₂
  have hinf : H₁ ⊓ H₂ = _root_.LinearMap.range (_root_.LinearMap.inl ℚ ℚ (ℚ × ℚ)) := by
    ext ⟨x, y, z⟩
    simp [H₁, H₂, φ₁, φ₂, Prod.ext_iff, eq_comm, and_comm]
  have hC : finrank ℚ ↥(H₁ ⊓ H₂) = 1 := by
    rw [hinf, _root_.LinearMap.finrank_range_of_inj _root_.LinearMap.inl_injective, finrank_self]
  let o : _root_.Orientation ℚ (ℚ × ℚ × ℚ) (Fin 3) :=
    (finBasisOfFinrankEq ℚ (ℚ × ℚ × ℚ) hV).orientation
  have hv₁₂ : ((0 : ℚ), (0 : ℚ), (1 : ℚ)) ∈ H₂ := by simp [H₂, φ₂]
  have hv₁₁ : ((0 : ℚ), (0 : ℚ), (1 : ℚ)) ∉ H₁ := by simp [H₁, φ₁]
  have hv₂₁ : ((0 : ℚ), (1 : ℚ), (0 : ℚ)) ∈ H₁ := by simp [H₁, φ₁]
  have hv₂₂ : ((0 : ℚ), (1 : ℚ), (0 : ℚ)) ∉ H₂ := by simp [H₂, φ₂]
  have hanti :=
    map_transverse_transverse_corner_anticomm o hV hH₁ hH₂ hC hv₁₂ hv₁₁ hv₂₁ hv₂₂
  refine ⟨H₁, H₂, o, hV, hH₁, hH₂, hC, (0, 0, 1), (0, 1, 0), hv₁₂, hv₁₁, hv₂₁, hv₂₂,
    Module.nontrivial_of_finrank_eq_succ hC, hanti, ?_⟩
  rw [hanti]
  exact (Module.Ray.ne_neg_self _).symm

end CornerAnticomm

end Orientation

end PaperLib

end
