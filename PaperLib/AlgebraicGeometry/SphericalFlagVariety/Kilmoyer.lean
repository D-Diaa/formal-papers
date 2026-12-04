module

public import PaperLib.GroupTheory.Coxeter.DoubleCoset
public import TauCeti.GroupTheory.DoubleCoset.Identity

import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Minimal Double-Coset Representatives and Kilmoyer's Parabolic Intersection Theorem

This module formalizes length-minimality and quotient characterizations of minimal
$(I, J)$-double-coset representatives ${}^I W^J$ (imported from
`PaperLib.GroupTheory.Coxeter.DoubleCoset`), the right Kilmoyer intersection index set
$K_R(I, J, d)$, Kilmoyer's right parabolic intersection theorem
$d^{-1} W_I d \cap W_J = W_{K_R(I, J, d)}$, and unique length-additive three-factor double-coset
factorizations (`\label{sec:double-flag-varieties}`).

## Main declarations

- `CoxeterSystem.rightKilmoyerSet`, `CoxeterSystem.rightKilmoyerSet_one`,
  `CoxeterSystem.isMinimalDoubleCosetRep_iff_descents`,
  `CoxeterSystem.isMinimalDoubleCosetRep_iff_forall`
- `CoxeterSystem.IsMinimalDoubleCosetRep.bruhatLE_mul_mul`,
  `CoxeterSystem.existsUnique_isMinimalDoubleCosetRep_mem_doubleCoset`
- `CoxeterSystem.minimalDoubleCosetRepEquiv`
- `CoxeterSystem.IsMinimalDoubleCosetRep.exists_mem_conj_simple_eq`,
  `CoxeterSystem.IsMinimalDoubleCosetRep.conj_simple_mem_range_inter_parabolic`,
  `CoxeterSystem.IsMinimalDoubleCosetRep.parabolic_map_conj_inv_inf_parabolic`
- `CoxeterSystem.IsMinimalDoubleCosetRep.length_mul_mul`,
  `CoxeterSystem.IsMinimalDoubleCosetRep.existsUnique_mul_mul_of_mem_doubleCoset`,
  `CoxeterSystem.IsMinimalDoubleCosetRep.doubleCosetFactorEquiv`
- `CoxeterSystem.exists_rightKilmoyerSet_and_doubleCoset_permCoxeterSystem`
-/

@[expose] public section

open scoped Pointwise

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **right Kilmoyer intersection index set**
$K_R(I, J, d) \coloneqq \{j \in J \mid d s_j d^{-1} \in W_I\} \subseteq J$. -/
def rightKilmoyerSet (I J : Set B) (d : W) : Set B :=
  {j ∈ J | d * cs.simple j * d⁻¹ ∈ cs.parabolic I}

/-- Definitional unfolding lemma for `CoxeterSystem.rightKilmoyerSet`. -/
theorem rightKilmoyerSet_def (I J : Set B) (d : W) :
    cs.rightKilmoyerSet I J d = {j ∈ J | d * cs.simple j * d⁻¹ ∈ cs.parabolic I} := rfl

/-- Membership characterization for the right Kilmoyer intersection index set $K_R(I, J, d)$. -/
@[simp, grind =]
theorem mem_rightKilmoyerSet_iff {I J : Set B} {d : W} {j : B} :
    j ∈ cs.rightKilmoyerSet I J d ↔ j ∈ J ∧ d * cs.simple j * d⁻¹ ∈ cs.parabolic I := Iff.rfl

/-- The right Kilmoyer intersection index set $K_R(I, J, d)$ is contained in $J$. -/
theorem rightKilmoyerSet_subset (I J : Set B) (d : W) : cs.rightKilmoyerSet I J d ⊆ J :=
  fun _ hj ↦ hj.1

/-- For the identity representative `1`, the right Kilmoyer intersection index set
$K_R(I, J, 1)$ equals $I \cap J$. -/
@[simp, grind =]
theorem rightKilmoyerSet_one (I J : Set B) : cs.rightKilmoyerSet I J 1 = I ∩ J := by
  ext j
  simp [cs.simple_mem_parabolic_iff, and_comm]

private lemma bruhatLE_mul_left_of_forall_not_isLeftDescent {I : Set B} {d u x : W}
    (hd : ∀ i ∈ I, ¬ cs.IsLeftDescent d i) (hx : x ∈ cs.parabolic I) (hdu : cs.BruhatLE d u) :
    cs.BruhatLE d (x * u) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hx; clear hx
  induction ω with
  | nil => simpa using hdu
  | cons i ω ih =>
    rw [cs.wordProd_cons, mul_assoc]
    exact (ih fun j hj ↦ hω j (List.mem_cons_of_mem i hj)).bruhatLE_simple_mul
      (hd i (hω i List.mem_cons_self))

/-- Descent characterization: $d \in {}^I W^J$ if and only if $d$ has no left descent in $I$ and
$d \in W^J$. -/
@[simp, grind =]
theorem isMinimalDoubleCosetRep_iff_descents {I J : Set B} {d : W} :
    cs.IsMinimalDoubleCosetRep I J d ↔
      (∀ i ∈ I, ¬ cs.IsLeftDescent d i) ∧ cs.IsMinimalCosetRep J d := by
  rw [cs.isMinimalDoubleCosetRep_iff, cs.isMinimalCosetRep_iff]

/-- Every $d \in {}^I W^J$ satisfies $d \le x d y$ in the Bruhat order for $x \in W_I$,
$y \in W_J$. -/
theorem IsMinimalDoubleCosetRep.bruhatLE_mul_mul {cs : CoxeterSystem M W} {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) {x y : W}
    (hx : x ∈ cs.parabolic I) (hy : y ∈ cs.parabolic J) : cs.BruhatLE d (x * d * y) := by
  obtain ⟨hI, hJ⟩ := cs.isMinimalDoubleCosetRep_iff_descents.mp hd; rw [mul_assoc]
  exact bruhatLE_mul_left_of_forall_not_isLeftDescent cs hI hx (hJ.bruhatLE_mul cs hy)

/-- Length-minimality characterization: $d \in {}^I W^J$ if and only if
$\ell(d) \le \ell(x d y)$ for all $x \in W_I$ and $y \in W_J$. -/
theorem isMinimalDoubleCosetRep_iff_forall {I J : Set B} {d : W} :
    cs.IsMinimalDoubleCosetRep I J d ↔
      ∀ x ∈ cs.parabolic I, ∀ y ∈ cs.parabolic J, cs.length d ≤ cs.length (x * d * y) := by
  refine ⟨fun hd x hx y hy ↦ (hd.bruhatLE_mul_mul hx hy).length_le, fun hd ↦ ?_⟩
  rw [cs.isMinimalDoubleCosetRep_iff]
  refine ⟨fun i hi hdesc ↦ ?_, fun j hj hdesc ↦ ?_⟩
  · have hle := hd (cs.simple i) (cs.simple_mem_parabolic hi) 1 (one_mem _)
    rw [mul_one] at hle
    exact hle.not_gt (by have := cs.isLeftDescent_iff.mp hdesc; omega)
  · have hle := hd 1 (one_mem _) (cs.simple j) (cs.simple_mem_parabolic hj)
    rw [one_mul] at hle
    exact hle.not_gt (by have := cs.isRightDescent_iff.mp hdesc; omega)

/-- Every double coset $W_I w W_J$ ($w \in W$) contains a unique minimal $(I, J)$-double-coset
representative $d \in {}^I W^J$. -/
theorem existsUnique_isMinimalDoubleCosetRep_mem_doubleCoset (I J : Set B) (w : W) :
    ∃! d : W, cs.IsMinimalDoubleCosetRep I J d ∧
      d ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) :=
  ⟨cs.minimalDoubleCosetRep I J w,
    ⟨cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w,
      cs.minimalDoubleCosetRep_mem_doubleCoset I J w⟩,
    fun _ h ↦ cs.eq_minimalDoubleCosetRep_iff.mpr h⟩

/-- Specification lemma for `CoxeterSystem.minimalDoubleCosetRep`: `cs.minimalDoubleCosetRep I J w`
is minimal in the double coset $W_I w W_J$ and belongs to it. -/
theorem minimalDoubleCosetRep_spec (I J : Set B) (w : W) :
    cs.IsMinimalDoubleCosetRep I J (cs.minimalDoubleCosetRep I J w) ∧
      cs.minimalDoubleCosetRep I J w ∈
        DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) :=
  ⟨cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w,
    cs.minimalDoubleCosetRep_mem_doubleCoset I J w⟩

/-- Two elements share the same minimal $(I, J)$-double-coset representative iff they lie in the
same $(W_I, W_J)$-double coset. -/
theorem minimalDoubleCosetRep_eq_minimalDoubleCosetRep_iff {I J : Set B} {v w : W} :
    cs.minimalDoubleCosetRep I J v = cs.minimalDoubleCosetRep I J w ↔
      DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) v =
        DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) w := by
  rw [TauCeti.doubleCosetMk_eq_mk_iff_mem]
  refine ⟨fun h ↦ ?_, fun h ↦ cs.eq_minimalDoubleCosetRep_iff.mpr
    ⟨cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J v,
      DoubleCoset.doubleCoset_eq_of_mem h ▸ cs.minimalDoubleCosetRep_mem_doubleCoset I J v⟩⟩
  rw [← DoubleCoset.doubleCoset_eq_of_mem (cs.minimalDoubleCosetRep_mem_doubleCoset I J w),
    DoubleCoset.doubleCoset_eq_of_mem (h ▸ cs.minimalDoubleCosetRep_mem_doubleCoset I J v)]
  exact DoubleCoset.mem_doubleCoset_self _ _ v

/-- Canonical bijection ${}^I W^J \xrightarrow{\sim} W_I \backslash W / W_J$ sending a minimal
$(I, J)$-double-coset representative $d$ to its double coset $W_I d W_J$. -/
noncomputable def minimalDoubleCosetRepEquiv (I J : Set B) :
    {d : W // cs.IsMinimalDoubleCosetRep I J d} ≃
      DoubleCoset.Quotient (cs.parabolic I : Set W) (cs.parabolic J) where
  toFun d := DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) d.1
  invFun q := Quotient.liftOn' q
    (fun w ↦ ⟨cs.minimalDoubleCosetRep I J w,
      cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w⟩)
    fun _ _ hvw ↦ Subtype.ext <| cs.minimalDoubleCosetRep_eq_minimalDoubleCosetRep_iff.mpr
      (Quotient.sound' hvw)
  left_inv d := Subtype.ext d.2.minimalDoubleCosetRep_eq
  right_inv q := Quotient.inductionOn' q fun w ↦
    (TauCeti.doubleCosetMk_eq_mk_iff_mem _ _ w _).mpr
      (cs.minimalDoubleCosetRep_mem_doubleCoset I J w)

/-- Forward evaluation of `CoxeterSystem.minimalDoubleCosetRepEquiv` sends a minimal representative
$d \in {}^I W^J$ to its double coset $W_I d W_J$. -/
@[simp, grind =]
theorem minimalDoubleCosetRepEquiv_apply (I J : Set B)
    (d : {d : W // cs.IsMinimalDoubleCosetRep I J d}) :
    cs.minimalDoubleCosetRepEquiv I J d =
      DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) d.1 := rfl

/-- Inverse evaluation of `CoxeterSystem.minimalDoubleCosetRepEquiv` on a double coset $W_I w W_J$
returns `cs.minimalDoubleCosetRep I J w`. -/
@[simp, grind =]
theorem minimalDoubleCosetRepEquiv_symm_mk (I J : Set B) (w : W) :
    (cs.minimalDoubleCosetRepEquiv I J).symm
        (DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) w) =
      ⟨cs.minimalDoubleCosetRep I J w,
        cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w⟩ := rfl

private lemma exists_mem_simple_eq_of_mem_parabolic_length_one {K : Set B} {w : W}
    (hw : w ∈ cs.parabolic K) (hlen : cs.length w = 1) : ∃ i ∈ K, w = cs.simple i := by
  obtain ⟨ω, hred, hωK, hprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hw
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp (by rw [← hred.eq, hprod, hlen])
  rw [cs.wordProd_singleton] at hprod
  exact ⟨i, hωK i (List.mem_singleton_self i), hprod.symm⟩

private lemma exists_leftDescent_mem_of_mem_parabolic {I : Set B} {x : W}
    (hxI : x ∈ cs.parabolic I) (hne : cs.length x ≠ 0) :
    ∃ i ∈ I, cs.length (cs.simple i * x) + 1 = cs.length x := by
  obtain ⟨i, hiI, hdesc⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one (inv_mem hxI)
    fun h1 ↦ hne (by simp [inv_eq_one.mp h1])
  exact ⟨i, hiI, cs.isLeftDescent_iff.mp (cs.isRightDescent_inv_iff.mp hdesc)⟩

private lemma mem_map_conj_inv_parabolic_iff {I : Set B} {d y : W} :
    y ∈ (cs.parabolic I).map (MulAut.conj d⁻¹).toMonoidHom ↔ d * y * d⁻¹ ∈ cs.parabolic I := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ Subgroup.mem_map.mpr ⟨d * y * d⁻¹, hy, by simp; group⟩⟩
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
  simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using
    (show d * (d⁻¹ * x * d) * d⁻¹ = x by group).symm ▸ hx

private lemma length_wordProd_eraseIdx_lt {ω : List B} {k : ℕ} (hk : k < ω.length) :
    cs.length (cs.wordProd (ω.eraseIdx k)) < ω.length := by
  have h1 := cs.length_wordProd_le (ω.eraseIdx k)
  have h2 := List.length_eraseIdx_add_one hk
  omega

/-- For every $d \in {}^I W^J$ and $j \in K_R(I, J, d)$, the conjugate $d s_j d^{-1}$ is a simple
reflection $s_i$ with $i \in I$. -/
theorem IsMinimalDoubleCosetRep.exists_mem_conj_simple_eq {cs : CoxeterSystem M W}
    {I J : Set B} {d : W} (hd : cs.IsMinimalDoubleCosetRep I J d)
    {j : B} (hj : j ∈ cs.rightKilmoyerSet I J d) :
    ∃ i ∈ I, d * cs.simple j * d⁻¹ = cs.simple i := by
  obtain ⟨hI, hJ⟩ := cs.isMinimalDoubleCosetRep_iff_descents.mp hd
  have hlen1 := cs.length_mul_of_forall_not_isLeftDescent hj.2 hI
  rw [show (d * cs.simple j * d⁻¹) * d = d * cs.simple j by group,
    cs.length_mul_of_isMinimalCosetRep hJ (cs.simple_mem_parabolic hj.1), cs.length_simple] at hlen1
  exact exists_mem_simple_eq_of_mem_parabolic_length_one cs hj.2 (by omega)

/-- For every $d \in {}^I W^J$ and $j \in K_R(I, J, d)$, $d s_j d^{-1} \in S \cap W_I$. -/
theorem IsMinimalDoubleCosetRep.conj_simple_mem_range_inter_parabolic {cs : CoxeterSystem M W}
    {I J : Set B} {d : W} (hd : cs.IsMinimalDoubleCosetRep I J d)
    {j : B} (hj : j ∈ cs.rightKilmoyerSet I J d) :
    d * cs.simple j * d⁻¹ ∈ Set.range cs.simple ∩ (cs.parabolic I : Set W) :=
  let ⟨i, _, heq⟩ := hd.exists_mem_conj_simple_eq hj; ⟨⟨i, heq.symm⟩, hj.2⟩

/-- **Kilmoyer's parabolic intersection theorem**: for every $d \in {}^I W^J$,
$d^{-1} W_I d \cap W_J = W_{K_R(I, J, d)}$. -/
theorem IsMinimalDoubleCosetRep.parabolic_map_conj_inv_inf_parabolic {cs : CoxeterSystem M W}
    {I J : Set B} {d : W} (hd : cs.IsMinimalDoubleCosetRep I J d) :
    (cs.parabolic I).map (MulAut.conj d⁻¹).toMonoidHom ⊓ cs.parabolic J =
      cs.parabolic (cs.rightKilmoyerSet I J d) := by
  obtain ⟨hI, hJ⟩ := cs.isMinimalDoubleCosetRep_iff_descents.mp hd
  refine le_antisymm ?_ ?_
  · intro y ⟨hyI, hyJ⟩
    suffices ∀ n : ℕ, ∀ x y : W, x ∈ cs.parabolic I → y ∈ cs.parabolic J →
        x * d = d * y → cs.length y = n → y ∈ cs.parabolic (cs.rightKilmoyerSet I J d) from
      this (cs.length y) (d * y * d⁻¹) y ((mem_map_conj_inv_parabolic_iff cs).mp hyI) hyJ
        (by group) rfl
    intro n; induction n with
    | zero => intro _ y _ _ _ hy0; rw [cs.length_eq_zero_iff.mp hy0]; exact one_mem _
    | succ n ih =>
      intro x y hxI hyJ hxd hyn
      have hlen_eq : cs.length x + cs.length d = cs.length d + cs.length y := by
        rw [← cs.length_mul_of_forall_not_isLeftDescent hxI hI, hxd,
          cs.length_mul_of_isMinimalCosetRep hJ hyJ]
      obtain ⟨i, hiI, hx'_step⟩ := exists_leftDescent_mem_of_mem_parabolic cs hxI (by omega)
      let x' : W := cs.simple i * x
      have hx'I : x' ∈ cs.parabolic I := mul_mem (cs.simple_mem_parabolic hiI) hxI
      have hx'_len : cs.length x' = n := by change cs.length x' + 1 = _ at hx'_step; omega
      have hsidy : cs.simple i * (d * y) = x' * d := by simp [x', ← hxd, mul_assoc]
      obtain ⟨α, hαred, hαprod⟩ := cs.exists_isReduced d
      obtain ⟨ω, hωred, hωJ, hωprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hyJ
      have hdy_prod : cs.wordProd (α ++ ω) = d * y := by
        rw [cs.wordProd_append, ← hαprod, hωprod]
      have hcat : cs.IsReduced (α ++ ω) := by
        rw [IsReduced, hdy_prod, cs.length_mul_of_isMinimalCosetRep hJ hyJ,
          List.length_append, ← hαred.eq, ← hαprod, ← hωred.eq, hωprod]
      have hdesc_dy : cs.IsLeftDescent (cs.wordProd (α ++ ω)) i := by
        rw [hdy_prod, IsLeftDescent, hsidy, cs.length_mul_of_forall_not_isLeftDescent hx'I hI,
          cs.length_mul_of_isMinimalCosetRep hJ hyJ, hx'_len, hyn]; omega
      obtain ⟨k, hk, hke, -⟩ := cs.exchangeCondition hcat hdesc_dy
      rw [hdy_prod] at hke; rw [List.length_append] at hk
      rcases Nat.lt_or_ge k α.length with hkα | hkα
      · rw [List.eraseIdx_append_of_lt_length hkα, cs.wordProd_append, hωprod, ← mul_assoc] at hke
        have hlt := length_wordProd_eraseIdx_lt cs hkα
        rw [(mul_right_cancel hke).symm, cs.not_isLeftDescent_iff.mp (hI i hiI),
          ← hαred.eq, ← hαprod] at hlt; omega
      · rw [List.eraseIdx_append_of_length_le hkα, cs.wordProd_append, ← hαprod] at hke
        let y₁ : W := cs.wordProd (ω.eraseIdx (k - α.length))
        have hy₁J : y₁ ∈ cs.parabolic J := cs.wordProd_mem_parabolic fun a ha ↦
          hωJ a (List.mem_of_mem_eraseIdx ha)
        have hdw₁ : d * (y₁ * y⁻¹) = cs.simple i * d := by
          rw [← mul_assoc, show d * y₁ = cs.simple i * (d * y) from hke.symm]; group
        have hw₁_len : cs.length (y₁ * y⁻¹) = 1 := by
          have h1 := cs.length_mul_of_isMinimalCosetRep hJ (mul_mem hy₁J (inv_mem hyJ))
          rw [hdw₁, cs.not_isLeftDescent_iff.mp (hI i hiI)] at h1; omega
        obtain ⟨j, hjJ, hτprod⟩ := exists_mem_simple_eq_of_mem_parabolic_length_one cs
          (mul_mem hy₁J (inv_mem hyJ)) hw₁_len
        have hjK : j ∈ cs.rightKilmoyerSet I J d := ⟨hjJ, by
          rw [← hτprod, hdw₁, show (cs.simple i * d) * d⁻¹ = cs.simple i by group]
          exact cs.simple_mem_parabolic hiI⟩
        have hx'd : x' * d = d * y₁ := hsidy.symm.trans hke
        have hy₁_len : cs.length y₁ = n := by
          have h1 := cs.length_mul_of_forall_not_isLeftDescent hx'I hI
          rw [hx'd, cs.length_mul_of_isMinimalCosetRep hJ hy₁J, hx'_len] at h1; omega
        rw [show y = cs.simple j * y₁ by
          rw [show y₁ = cs.simple j * y by rw [← hτprod]; group, cs.simple_mul_simple_cancel_left]]
        exact mul_mem (cs.simple_mem_parabolic hjK) (ih x' y₁ hx'I hy₁J hx'd hy₁_len)
  · rw [cs.parabolic_le_iff]
    exact fun j hj ↦ ⟨(mem_map_conj_inv_parabolic_iff cs).mpr hj.2, cs.simple_mem_parabolic hj.1⟩

/-- **Length additivity for Kilmoyer double-coset factorizations**: for $d \in {}^I W^J$,
$x \in W_I$, and $y \in W_J$ having no left descent in $K_R(I, J, d)$,
$\ell(x d y) = \ell(x) + \ell(d) + \ell(y)$. -/
theorem IsMinimalDoubleCosetRep.length_mul_mul {cs : CoxeterSystem M W}
    {I J : Set B} {d x y : W} (hd : cs.IsMinimalDoubleCosetRep I J d)
    (hx : x ∈ cs.parabolic I) (hy : y ∈ cs.parabolic J)
    (hyK : ∀ j ∈ cs.rightKilmoyerSet I J d, ¬ cs.IsLeftDescent y j) :
    cs.length (x * d * y) = cs.length x + cs.length d + cs.length y := by
  obtain ⟨_, hJ⟩ := cs.isMinimalDoubleCosetRep_iff_descents.mp hd
  suffices ∀ n : ℕ, ∀ x : W, x ∈ cs.parabolic I → cs.length x = n →
      cs.length (x * d * y) = cs.length x + cs.length d + cs.length y from
    this (cs.length x) x hx rfl
  intro n; induction n with
  | zero =>
    intro x _ hx0; rw [cs.length_eq_zero_iff.mp hx0, one_mul, cs.length_one, zero_add]
    exact cs.length_mul_of_isMinimalCosetRep hJ hy
  | succ n ih =>
    intro x hxI hxn
    obtain ⟨i, hiI, hx'_step⟩ := exists_leftDescent_mem_of_mem_parabolic cs hxI (by omega)
    let x' : W := cs.simple i * x
    have hx'I : x' ∈ cs.parabolic I := mul_mem (cs.simple_mem_parabolic hiI) hxI
    have hx'_len : cs.length x' = n := by change cs.length x' + 1 = _ at hx'_step; omega
    have hIH : cs.length (x' * d * y) = n + cs.length d + cs.length y := by
      rw [ih x' hx'I hx'_len, hx'_len]
    have hx_eq : x = cs.simple i * x' := by simp [x', cs.simple_mul_simple_cancel_left]
    have hnot : ¬ cs.IsLeftDescent (x' * d * y) i := fun hdesc ↦ by
      obtain ⟨ξ, hξred, _, hξprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hx'I
      obtain ⟨α, hαred, hαprod⟩ := cs.exists_isReduced d
      obtain ⟨η, hηred, hηJ, hηprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hy
      have hprod_all : cs.wordProd (ξ ++ α ++ η) = x' * d * y := by
        rw [cs.wordProd_append, cs.wordProd_append, hξprod, ← hαprod, hηprod]
      have hcat : cs.IsReduced (ξ ++ α ++ η) := by
        rw [IsReduced, hprod_all, hIH, List.length_append, List.length_append,
          ← hξred.eq, hξprod, hx'_len, ← hαred.eq, ← hαprod, ← hηred.eq, hηprod]
      rw [← hprod_all] at hdesc
      obtain ⟨k, hk, hke, -⟩ := cs.exchangeCondition hcat hdesc
      rw [hprod_all] at hke; rw [List.length_append, List.length_append] at hk
      rcases Nat.lt_or_ge k (ξ.length + α.length) with hkξα | hkξα
      · rcases Nat.lt_or_ge k ξ.length with hkξ | hkα
        · rw [List.eraseIdx_append_of_lt_length (by rwa [List.length_append]),
            List.eraseIdx_append_of_lt_length hkξ, cs.wordProd_append, cs.wordProd_append,
            ← hαprod, hηprod] at hke
          have heq1 : cs.wordProd (ξ.eraseIdx k) * d = cs.simple i * (x' * d) :=
            mul_right_cancel (b := y) (by simpa only [mul_assoc] using hke.symm)
          have hlt := length_wordProd_eraseIdx_lt cs hkξ
          rw [show cs.wordProd (ξ.eraseIdx k) = x by
            rw [hx_eq]; exact mul_right_cancel (heq1.trans (mul_assoc _ _ _).symm),
            hxn, ← hξred.eq, hξprod, hx'_len] at hlt; omega
        · rw [List.eraseIdx_append_of_lt_length (by rwa [List.length_append]),
            List.eraseIdx_append_of_length_le hkα, cs.wordProd_append, cs.wordProd_append,
            hξprod, hηprod] at hke
          have heq1 : x' * cs.wordProd (α.eraseIdx (k - ξ.length)) = cs.simple i * (x' * d) :=
            mul_right_cancel (b := y) (by simpa only [mul_assoc] using hke.symm)
          have hmin := cs.isMinimalDoubleCosetRep_iff_forall.mp hd (x'⁻¹ * cs.simple i * x')
            (mul_mem (mul_mem (inv_mem hx'I) (cs.simple_mem_parabolic hiI)) hx'I) 1 (one_mem _)
          rw [mul_one, show x'⁻¹ * cs.simple i * x' * d = cs.wordProd (α.eraseIdx (k - ξ.length)) by
            rw [show x'⁻¹ * cs.simple i * x' * d = x'⁻¹ * (cs.simple i * (x' * d)) by group,
              ← heq1]; group] at hmin
          have hlt := length_wordProd_eraseIdx_lt cs (by omega : k - ξ.length < α.length)
          rw [← hαred.eq, ← hαprod] at hlt; omega
      · rw [List.eraseIdx_append_of_length_le (by rwa [List.length_append]),
          cs.wordProd_append, cs.wordProd_append, hξprod, ← hαprod] at hke
        let y' : W := cs.wordProd (η.eraseIdx (k - (ξ.length + α.length)))
        have hy'J : y' ∈ cs.parabolic J := cs.wordProd_mem_parabolic fun a ha ↦
          hηJ a (List.mem_of_mem_eraseIdx ha)
        have heq_y : x' * d * y' = cs.simple i * (x' * d * y) := by
          simpa [y', List.length_append, mul_assoc] using hke.symm
        have hkI : d * (y' * y⁻¹) * d⁻¹ ∈ cs.parabolic I := by
          rw [show d * (y' * y⁻¹) * d⁻¹ = x'⁻¹ * cs.simple i * x' by
            calc d * (y' * y⁻¹) * d⁻¹ = (x'⁻¹ * (x' * d * y')) * y⁻¹ * d⁻¹ := by group
              _ = x'⁻¹ * cs.simple i * x' := by rw [heq_y]; group]
          exact mul_mem (mul_mem (inv_mem hx'I) (cs.simple_mem_parabolic hiI)) hx'I
        have hkK : y' * y⁻¹ ∈ cs.parabolic (cs.rightKilmoyerSet I J d) :=
          hd.parabolic_map_conj_inv_inf_parabolic ▸
            ⟨(mem_map_conj_inv_parabolic_iff cs).mpr hkI,
              (cs.parabolic J).mul_mem hy'J ((cs.parabolic J).inv_mem hy)⟩
        have hlen_ky := cs.length_mul_of_forall_not_isLeftDescent hkK hyK
        rw [inv_mul_cancel_right] at hlen_ky
        have hlt := length_wordProd_eraseIdx_lt cs
          (by omega : k - (ξ.length + α.length) < η.length)
        rw [← hηred.eq, hηprod] at hlt; change cs.length y' < _ at hlt; omega
    have hstep := cs.not_isLeftDescent_iff.mp hnot
    rw [show cs.simple i * (x' * d * y) = x * d * y by rw [hx_eq]; group, hIH] at hstep
    rw [hstep, hxn]; omega

/-- **Unique length-additive double-coset factorization**: for every $d \in {}^I W^J$ and every
$w \in W_I d W_J$, there exists a unique pair $(x, y) \in W_I \times W_J$ such that $y$ has no left
descent in $K_R(I, J, d)$ and $w = x d y$. -/
theorem IsMinimalDoubleCosetRep.existsUnique_mul_mul_of_mem_doubleCoset {cs : CoxeterSystem M W}
    {I J : Set B} {d w : W} (hd : cs.IsMinimalDoubleCosetRep I J d)
    (hw : w ∈ DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)) :
    ∃! p : W × W, p.1 ∈ cs.parabolic I ∧ p.2 ∈ cs.parabolic J ∧
      (∀ j ∈ cs.rightKilmoyerSet I J d, ¬ cs.IsLeftDescent p.2 j) ∧ w = p.1 * d * p.2 := by
  obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hw
  obtain ⟨⟨k, y⟩, ⟨hkK, hyK, hy₀_eq⟩, _⟩ :=
    cs.existsUnique_mem_parabolic_mul (cs.rightKilmoyerSet I J d) y₀
  have hk_inf : k ∈ (cs.parabolic I).map (MulAut.conj d⁻¹).toMonoidHom ⊓ cs.parabolic J :=
    hd.parabolic_map_conj_inv_inf_parabolic.symm ▸ hkK
  have hyJ : y ∈ cs.parabolic J := (show y = k⁻¹ * y₀ by rw [hy₀_eq, inv_mul_cancel_left]) ▸
    (cs.parabolic J).mul_mem ((cs.parabolic J).inv_mem hk_inf.2) hy₀
  let x := x₀ * (d * k * d⁻¹)
  have hxI : x ∈ cs.parabolic I := mul_mem hx₀ ((mem_map_conj_inv_parabolic_iff cs).mp hk_inf.1)
  have hw_eq : x₀ * d * y₀ = x * d * y := by rw [hy₀_eq]; simp only [x]; group
  refine ⟨(x, y), ⟨hxI, hyJ, hyK, hw_eq⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨hx'I, hy'J, hy'K, heq⟩
  have hk'I : d * (y' * y⁻¹) * d⁻¹ ∈ cs.parabolic I := by
    rw [show d * (y' * y⁻¹) * d⁻¹ = x'⁻¹ * x by
      calc d * (y' * y⁻¹) * d⁻¹ = x'⁻¹ * (x' * d * y') * y⁻¹ * d⁻¹ := by group
        _ = x'⁻¹ * x := by rw [← heq, hw_eq]; group]
    exact mul_mem (inv_mem hx'I) hxI
  have hk'K : y' * y⁻¹ ∈ cs.parabolic (cs.rightKilmoyerSet I J d) :=
    hd.parabolic_map_conj_inv_inf_parabolic ▸
      ⟨(mem_map_conj_inv_parabolic_iff cs).mpr hk'I,
        (cs.parabolic J).mul_mem hy'J ((cs.parabolic J).inv_mem hyJ)⟩
  obtain ⟨_, -, huniqK⟩ := cs.existsUnique_mem_parabolic_mul (cs.rightKilmoyerSet I J d) y'
  have hy'_eq_y : y' = y := (congrArg Prod.snd
    ((huniqK (y' * y⁻¹, y) ⟨hk'K, hyK, (inv_mul_cancel_right y' y).symm⟩).trans
      (huniqK (1, y') ⟨one_mem _, hy'K, (one_mul y').symm⟩).symm)).symm
  subst hy'_eq_y
  exact Prod.ext (mul_right_cancel (mul_right_cancel (heq.symm.trans hw_eq))) rfl

/-- Bundled Kilmoyer three-factor equivalence
$\{(x, y) \in W_I \times W_J \mid \forall j \in K_R(I, J, d),\; \neg\mathrm{IsLeftDescent}(y, j)\}
\xrightarrow{\sim} W_I d W_J$ sending $(x, y) \mapsto x d y$ for $d \in {}^I W^J$. -/
noncomputable def IsMinimalDoubleCosetRep.doubleCosetFactorEquiv {cs : CoxeterSystem M W}
    {I J : Set B} {d : W} (hd : cs.IsMinimalDoubleCosetRep I J d) :
    {p : W × W // p.1 ∈ cs.parabolic I ∧ p.2 ∈ cs.parabolic J ∧
      ∀ j ∈ cs.rightKilmoyerSet I J d, ¬ cs.IsLeftDescent p.2 j} ≃
      DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J) :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.1.1 * d * p.1.2,
      DoubleCoset.mem_doubleCoset.mpr ⟨p.1.1, p.2.1, p.1.2, p.2.2.1, rfl⟩⟩)
    ⟨fun p₁ p₂ h ↦ by
      obtain ⟨_, -, huniq⟩ := hd.existsUnique_mul_mul_of_mem_doubleCoset
        (DoubleCoset.mem_doubleCoset.mpr ⟨p₁.1.1, p₁.2.1, p₁.1.2, p₁.2.2.1, rfl⟩)
      exact Subtype.ext ((huniq p₁.1 ⟨p₁.2.1, p₁.2.2.1, p₁.2.2.2, rfl⟩).trans
        (huniq p₂.1 ⟨p₂.2.1, p₂.2.2.1, p₂.2.2.2, congrArg Subtype.val h⟩).symm),
     fun w ↦ by
      obtain ⟨p, ⟨hx, hy, hyK, hw⟩, -⟩ := hd.existsUnique_mul_mul_of_mem_doubleCoset w.2
      exact ⟨⟨p, hx, hy, hyK⟩, Subtype.ext hw.symm⟩⟩

/-- Forward evaluation of `IsMinimalDoubleCosetRep.doubleCosetFactorEquiv` sends `(x, y)` to
`x * d * y`. -/
@[simp, grind =]
theorem IsMinimalDoubleCosetRep.coe_doubleCosetFactorEquiv_apply {cs : CoxeterSystem M W}
    {I J : Set B} {d : W} (hd : cs.IsMinimalDoubleCosetRep I J d)
    (p : {p : W × W // p.1 ∈ cs.parabolic I ∧ p.2 ∈ cs.parabolic J ∧
      ∀ j ∈ cs.rightKilmoyerSet I J d, ¬ cs.IsLeftDescent p.2 j}) :
    (hd.doubleCosetFactorEquiv p : W) = p.1.1 * d * p.1.2 := rfl

/-- Applying `IsMinimalDoubleCosetRep.doubleCosetFactorEquiv.symm` to the product `x * d * y` of
an admissible pair `(x, y)` recovers `(x, y)`. -/
@[simp]
theorem IsMinimalDoubleCosetRep.doubleCosetFactorEquiv_symm_apply {cs : CoxeterSystem M W}
    {I J : Set B} {d : W} (hd : cs.IsMinimalDoubleCosetRep I J d)
    (p : {p : W × W // p.1 ∈ cs.parabolic I ∧ p.2 ∈ cs.parabolic J ∧
      ∀ j ∈ cs.rightKilmoyerSet I J d, ¬ cs.IsLeftDescent p.2 j}) :
    hd.doubleCosetFactorEquiv.symm
        ⟨p.1.1 * d * p.1.2,
          DoubleCoset.mem_doubleCoset.mpr ⟨p.1.1, p.2.1, p.1.2, p.2.2.1, rfl⟩⟩ = p :=
  hd.doubleCosetFactorEquiv.symm_apply_apply p

/-! ### Concrete `[Nontrivial]` non-vacuity witness on `Equiv.Perm (Fin 4)` -/

section NonVacuity

private lemma not_isRightDescent_simple_of_ne {a b : B} (hab : a ≠ b) :
    ¬ cs.IsRightDescent (cs.simple a) b := fun hd ↦ by
  have hlen := cs.isRightDescent_iff.mp hd
  rw [cs.length_simple] at hlen
  have h1 : cs.simple a * cs.simple b = 1 := cs.length_eq_zero_iff.mp (by omega)
  exact hab (cs.simple_injective ((mul_eq_one_iff_eq_inv.mp h1).trans (cs.inv_simple b)))

/-- Concrete non-vacuity and separation witness on the symmetric group `Equiv.Perm (Fin 4)`
equipped with `TauCeti.permCoxeterSystem 4` (type `A₃` on `Fin 3`): for `I = {0}` and
`J = {0, 1}`, the non-identity simple reflection `d = s₂` is `(I, J)`-minimal while `d * s₀` is
not, its right Kilmoyer set is the proper nonempty subset `K_R(I, J, d) = {0} ⊂ J` (with
`0 ∈ K_R(I, J, d)` and `1 ∉ K_R(I, J, d)`), the parabolic intersection
`d⁻¹ W_I d ⊓ W_J = W_{0}` is nontrivial, the three-factor product `s₀ * d * s₁` achieves additive
length `1 + 1 + 1 = 3` above `d` in Bruhat order, and the double-coset quotient `W_I \ W / W_J`
is nontrivial (`1` and `d` represent distinct double cosets). -/
theorem exists_rightKilmoyerSet_and_doubleCoset_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 4
    ∃ (I J : Set (Fin 3)) (d x y : Equiv.Perm (Fin 4)),
      Nontrivial (Equiv.Perm (Fin 4)) ∧
      d ≠ 1 ∧
      cs.IsMinimalDoubleCosetRep I J d ∧
      ¬ cs.IsMinimalDoubleCosetRep I J (d * cs.simple 0) ∧
      cs.rightKilmoyerSet I J d = {0} ∧
      (0 : Fin 3) ∈ cs.rightKilmoyerSet I J d ∧
      (1 : Fin 3) ∉ cs.rightKilmoyerSet I J d ∧
      Nontrivial (cs.parabolic (cs.rightKilmoyerSet I J d)) ∧
      (cs.parabolic I).map (MulAut.conj d⁻¹).toMonoidHom ⊓ cs.parabolic J =
        cs.parabolic {0} ∧
      x ∈ cs.parabolic I ∧
      y ∈ cs.parabolic J ∧
      (∀ j ∈ cs.rightKilmoyerSet I J d, ¬ cs.IsLeftDescent y j) ∧
      cs.length (x * d * y) = 3 ∧
      cs.BruhatLE d (x * d * y) ∧
      Nontrivial (DoubleCoset.Quotient (cs.parabolic I : Set (Equiv.Perm (Fin 4)))
        (cs.parabolic J)) ∧
      DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) 1 ≠
        DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) d := by
  let cs := TauCeti.permCoxeterSystem 4
  let I : Set (Fin 3) := {0}
  let J : Set (Fin 3) := {0, 1}
  let d : Equiv.Perm (Fin 4) := cs.simple 2
  have hd_min : cs.IsMinimalDoubleCosetRep I J d := by
    rw [cs.isMinimalDoubleCosetRep_iff_isMinimalCosetRep, cs.inv_simple]
    refine ⟨cs.isMinimalCosetRep_iff.mpr fun i hi ↦ ?_,
      cs.isMinimalCosetRep_iff.mpr fun j hj ↦ ?_⟩
    · rcases hi with rfl
      exact not_isRightDescent_simple_of_ne cs (by decide)
    · rcases hj with rfl | rfl <;> exact not_isRightDescent_simple_of_ne cs (by decide)
  have hnot_min : ¬ cs.IsMinimalDoubleCosetRep I J (d * cs.simple 0) := fun h ↦ by
    have hlen_d : cs.length d = 1 := cs.length_simple 2
    have hlen_mul := cs.not_isRightDescent_iff.mp ((cs.isMinimalDoubleCosetRep_iff.mp hd_min).2 0
      (Or.inl rfl))
    have hdesc : cs.IsRightDescent (d * cs.simple 0) 0 := by
      rw [CoxeterSystem.IsRightDescent, mul_assoc, cs.simple_mul_simple_self, mul_one]
      omega
    exact (cs.isMinimalDoubleCosetRep_iff.mp h).2 0 (Or.inl rfl) hdesc
  have hcomm02 : cs.simple 0 * d = d * cs.simple 0 :=
    (cs.commute_simple_of_eq_two (TauCeti.coxeterMatrixA_eq_two (Or.inl (by decide)))).eq
  have hkil : cs.rightKilmoyerSet I J d = {0} := by
    ext j
    rw [cs.mem_rightKilmoyerSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hjJ, hconj⟩
      rcases hjJ with rfl | rfl
      · rfl
      · exfalso
        obtain ⟨i, hiI, heq⟩ := hd_min.exists_mem_conj_simple_eq ⟨Or.inr rfl, hconj⟩
        rcases hiI with rfl
        have hmul : d * cs.simple (1 : Fin 3) = cs.simple 0 * d := by
          have := congrArg (· * d) heq
          simpa [mul_assoc] using this
        have h10 : cs.simple (1 : Fin 3) = cs.simple 0 := mul_left_cancel (hmul.trans hcomm02)
        exact absurd (cs.simple_injective h10) (by decide)
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rw [← hcomm02, mul_inv_cancel_right]
      exact cs.simple_mem_parabolic (Set.mem_singleton 0)
  have h0_mem : (0 : Fin 3) ∈ cs.rightKilmoyerSet I J d := by rw [hkil]; exact Set.mem_singleton 0
  have h1_not : (1 : Fin 3) ∉ cs.rightKilmoyerSet I J d := by rw [hkil]; decide
  have hnt_sub : Nontrivial (cs.parabolic (cs.rightKilmoyerSet I J d)) :=
    ⟨⟨⟨cs.simple 0, hkil ▸ cs.simple_mem_parabolic (Set.mem_singleton 0)⟩, 1,
      fun h ↦ cs.simple_ne_one 0 (congrArg Subtype.val h)⟩⟩
  have hinf : (cs.parabolic I).map (MulAut.conj d⁻¹).toMonoidHom ⊓ cs.parabolic J =
      cs.parabolic {0} := by
    rw [hd_min.parabolic_map_conj_inv_inf_parabolic, hkil]
  have hxI : cs.simple 0 ∈ cs.parabolic I := cs.simple_mem_parabolic (Set.mem_singleton 0)
  have hyJ : cs.simple 1 ∈ cs.parabolic J := cs.simple_mem_parabolic (Or.inr rfl)
  have hyK : ∀ j ∈ cs.rightKilmoyerSet I J d, ¬ cs.IsLeftDescent (cs.simple 1) j := by
    intro j hj hdesc
    rw [hkil] at hj
    rcases hj with rfl
    have hlen := cs.isLeftDescent_iff.mp hdesc
    rw [cs.length_simple] at hlen
    have h1 : cs.simple (0 : Fin 3) * cs.simple 1 = 1 := cs.length_eq_zero_iff.mp (by omega)
    have h01 : cs.simple (0 : Fin 3) = cs.simple 1 :=
      (mul_eq_one_iff_eq_inv.mp h1).trans (cs.inv_simple 1)
    exact absurd (cs.simple_injective h01) (by decide)
  have hlen : cs.length (cs.simple 0 * d * cs.simple 1) = 3 := by
    rw [hd_min.length_mul_mul hxI hyJ hyK, cs.length_simple, cs.length_simple, cs.length_simple]
  have hbruhat : cs.BruhatLE d (cs.simple 0 * d * cs.simple 1) := hd_min.bruhatLE_mul_mul hxI hyJ
  have hne_mk : DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) 1 ≠
      DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) d := fun heq ↦
    cs.simple_ne_one 2
      ((cs.isMinimalDoubleCosetRep_one I J).eq_of_mem_doubleCoset hd_min
        ((TauCeti.doubleCosetMk_eq_mk_iff_mem (cs.parabolic I) (cs.parabolic J) 1 d).mp heq.symm))
  have hnt_quot : Nontrivial (DoubleCoset.Quotient (cs.parabolic I : Set (Equiv.Perm (Fin 4)))
      (cs.parabolic J)) := ⟨⟨_, _, hne_mk⟩⟩
  exact ⟨I, J, d, cs.simple 0, cs.simple 1, inferInstance, cs.simple_ne_one 2, hd_min, hnot_min,
    hkil, h0_mem, h1_not, hnt_sub, hinf, hxI, hyJ, hyK, hlen, hbruhat, hnt_quot, hne_mk⟩

end NonVacuity

end CoxeterSystem
