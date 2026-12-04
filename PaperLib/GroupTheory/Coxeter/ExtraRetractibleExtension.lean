module

public import PaperLib.GroupTheory.Coxeter.ExtraRetractibleSystem
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group

/-!
# Inductive Construction of Finite Extra Retractible Involution Systems

This module constructs finite groups admitting symmetric extra retractible involution systems
`Subgroup.IsExtraRetractible gen retract` in every dimension `d ≥ 1` under standard Lean axioms,
realizing Section 6 of T. Januszkiewicz and J. Świątkowski (*Hyperbolic Coxeter groups of large
dimension*, Comment. Math. Helv. **78** (2003), 555–583) in purely finite group-theoretic form via
Shapiro-induced semidirect extensions over facet kernels.

Starting from the cyclic two-element system `Subgroup.isExtraRetractible_zmod_two_fin_one` in
dimension `d = 1`, each inductive step embeds a `(d + 1)`-generator group into the finite product
over off-diagonal coordinate pairs `(k, j)` of induced semidirect extensions
`Ind_{(retract ({j'}ᶜ)).range}^{G}((retract ({j'}ᶜ)).ker) ⋊ G`, where coordinate `k` acts as the
base-coset involution supported on `(retract ({j'}ᶜ)).range` and the remaining coordinates act via
section homomorphisms built from the lower-dimensional retractions and extra retractions.
Evaluation at the identity coset yields the `(d + 1)`-dimensional extra retractions directly.

## Main declarations

* `Subgroup.isExtraRetractible_zmod_two_fin_one`: base-case extra retractible involution system on
  `ULift.{u} (Multiplicative (ZMod 2))` indexed by `Fin 1`.
* `Subgroup.exists_finite_isExtraRetractible`: for every `d ≥ 1`, there exists a finite group
  `G : Type u` with `gen : Fin d → G` and `retract : Finset (Fin d) → G →* G` satisfying
  `Subgroup.IsExtraRetractible gen retract`.
-/

@[expose] public section

namespace Subgroup

/-- Base-case symmetric extra retractible involution system on
`ULift.{u} (Multiplicative (ZMod 2))` indexed by `Fin 1`. -/
theorem isExtraRetractible_zmod_two_fin_one.{u} :
    IsExtraRetractible
      (fun _ : Fin 1 ↦ (⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ :
        ULift.{u} (Multiplicative (ZMod 2))))
      (fun A : Finset (Fin 1) ↦ if (0 : Fin 1) ∈ A then MonoidHom.id _ else 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨fun _ ↦ MonoidHom.id _, fun _ _ ↦ rfl⟩,
    ⟨fun k j hkj ↦ False.elim (hkj (Subsingleton.elim k j)),
      fun hkj ↦ False.elim (hkj (Subsingleton.elim _ _)),
      fun hkj ↦ False.elim (hkj (Subsingleton.elim _ _)),
      fun hkj ↦ False.elim (hkj (Subsingleton.elim _ _)),
      fun hkj ↦ False.elim (hkj (Subsingleton.elim _ _)),
      fun hkj ↦ False.elim (hkj (Subsingleton.elim _ _))⟩⟩
  · intro _
    apply ULift.ext
    change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
    rw [← ofAdd_add]
    decide
  · intro _ h
    have hd := congrArg (fun x : ULift.{u} (Multiplicative (ZMod 2)) ↦
      Multiplicative.toAdd x.down) h
    dsimp only at hd
    exact absurd hd (by decide)
  · rw [eq_top_iff]
    rintro ⟨x⟩ -
    have ha : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases ha (Multiplicative.toAdd x) with h0 | h1
    · have hx1 : (⟨x⟩ : ULift.{u} (Multiplicative (ZMod 2))) = 1 := by
        apply ULift.ext
        exact Multiplicative.toAdd.injective h0
      rw [hx1]
      exact Subgroup.one_mem _
    · have hxg : (⟨x⟩ : ULift.{u} (Multiplicative (ZMod 2))) =
          ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ := by
        apply ULift.ext
        exact Multiplicative.toAdd.injective h1
      rw [hxg]
      exact Subgroup.subset_closure ⟨0, rfl⟩
  · intro A i hi
    have hi0 : (0 : Fin 1) ∈ A := Subsingleton.elim i 0 ▸ hi
    simp [hi0]
  · intro A i hi
    have hi0 : (0 : Fin 1) ∉ A := Subsingleton.elim i 0 ▸ hi
    simp [hi0]

section Step

private def swapSubEquiv {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≠ q) :
    Equiv.Perm (Fin n) where
  toFun u := (finSuccAboveEquiv q).symm ⟨Equiv.swap p q (finSuccAboveEquiv p u).1, by
    have hu := (finSuccAboveEquiv p u).2
    by_cases hq : (finSuccAboveEquiv p u).1 = q
    · rw [hq, Equiv.swap_apply_right]
      exact hpq
    · rw [Equiv.swap_apply_of_ne_of_ne hu hq]
      exact hq⟩
  invFun v := (finSuccAboveEquiv p).symm ⟨Equiv.swap p q (finSuccAboveEquiv q v).1, by
    have hv := (finSuccAboveEquiv q v).2
    by_cases hp : (finSuccAboveEquiv q v).1 = p
    · rw [hp, Equiv.swap_apply_left]
      exact hpq.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hp hv]
      exact hp⟩
  left_inv u := by
    apply (finSuccAboveEquiv p).injective
    ext
    simp [Equiv.swap_apply_self]
  right_inv v := by
    apply (finSuccAboveEquiv q).injective
    ext
    simp [Equiv.swap_apply_self]

private lemma swapSubEquiv_symm {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≠ q) :
    (swapSubEquiv p q hpq).symm = swapSubEquiv q p hpq.symm := by
  apply Equiv.ext
  intro u
  apply (finSuccAboveEquiv p).injective
  ext
  simp [swapSubEquiv, Equiv.swap_comm]

private lemma swapSubEquiv_apply_other {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≠ q) :
    swapSubEquiv p q hpq ((finSuccAboveEquiv p).symm ⟨q, hpq.symm⟩) =
      (finSuccAboveEquiv q).symm ⟨p, hpq⟩ := by
  apply (finSuccAboveEquiv q).injective
  ext
  simp [swapSubEquiv]

private lemma swapSubEquiv_apply_of_ne {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≠ q)
    (i : Fin (n + 1)) (hip : i ≠ p) (hiq : i ≠ q) :
    swapSubEquiv p q hpq ((finSuccAboveEquiv p).symm ⟨i, hip⟩) =
      (finSuccAboveEquiv q).symm ⟨i, hiq⟩ := by
  apply (finSuccAboveEquiv q).injective
  ext
  simp [swapSubEquiv, Equiv.swap_apply_of_ne_of_ne hip hiq]

private def permSubEquiv {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Equiv.Perm (Fin n) where
  toFun u := (finSuccAboveEquiv k).symm ⟨σ (finSuccAboveEquiv (σ⁻¹ k) u).1, by
    intro hEq
    exact (finSuccAboveEquiv (σ⁻¹ k) u).2 (by simpa using congrArg σ.symm hEq)⟩
  invFun v := (finSuccAboveEquiv (σ⁻¹ k)).symm ⟨σ⁻¹ (finSuccAboveEquiv k v).1, by
    intro hEq
    exact (finSuccAboveEquiv k v).2 (by simpa using congrArg σ hEq)⟩
  left_inv u := by
    apply (finSuccAboveEquiv (σ⁻¹ k)).injective
    ext
    simp
  right_inv v := by
    apply (finSuccAboveEquiv k).injective
    ext
    simp

private abbrev OffIdx (n : ℕ) : Type :=
  {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2}

private def jIdx {n : ℕ} (p : OffIdx n) : Fin n :=
  (finSuccAboveEquiv p.1.1).symm ⟨p.1.2, p.2.symm⟩

private lemma permSubEquiv_jIdx {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (p : OffIdx n) :
    permSubEquiv σ p.1.1 (jIdx ⟨(σ⁻¹ p.1.1, σ⁻¹ p.1.2), fun h ↦ p.2 (σ⁻¹.injective h)⟩) =
      jIdx p := by
  apply (finSuccAboveEquiv p.1.1).injective
  ext
  simp [permSubEquiv, jIdx]

private def otherFin {d : ℕ} (hd : 1 ≤ d) (m : Fin (d + 1)) :
    {j : Fin (d + 1) // m ≠ j} :=
  if hm : m = 0 then
    ⟨⟨1, by omega⟩, fun h ↦ by
      have hv := congrArg Fin.val (hm.symm.trans h)
      simp at hv⟩
  else
    ⟨0, hm⟩

private lemma exists_notMem_of_ne_univ {d : ℕ} {A : Finset (Fin (d + 1))} (hA : A ≠ Finset.univ) :
    ∃ m : Fin (d + 1), m ∉ A := by
  by_contra! hall
  exact hA (Finset.eq_univ_iff_forall.mpr hall)

private noncomputable def missingCoord {d : ℕ} {A : Finset (Fin (d + 1))} (hA : A ≠ Finset.univ) :
    Fin (d + 1) :=
  (exists_notMem_of_ne_univ hA).choose

private lemma missingCoord_notMem {d : ℕ} {A : Finset (Fin (d + 1))} (hA : A ≠ Finset.univ) :
    missingCoord hA ∉ A :=
  (exists_notMem_of_ne_univ hA).choose_spec

variable {d : ℕ} {G : Type*} [Group G] {gen : Fin d → G} {retract : Finset (Fin d) → G →* G}

private noncomputable def permOf (hS : IsExtraRetractible gen retract) :
    Equiv.Perm (Fin d) → G →* G :=
  hS.2.1.choose

private lemma permOf_gen (hS : IsExtraRetractible gen retract)
    (π : Equiv.Perm (Fin d)) (i : Fin d) : permOf hS π (gen i) = gen (π i) :=
  hS.2.1.choose_spec π i

private noncomputable def extraOf (hS : IsExtraRetractible gen retract) :
    ∀ (k j : Fin d), k ≠ j → (retract ({k}ᶜ)).ker →* G :=
  hS.2.2.choose

private lemma extraOf_range (hS : IsExtraRetractible gen retract) {k j : Fin d} (hkj : k ≠ j)
    (n : (retract ({k}ᶜ)).ker) :
    extraOf hS k j hkj n ∈ (retract ({j}ᶜ)).range ∧
      extraOf hS k j hkj n ∈ (retract ({k}ᶜ)).ker :=
  hS.2.2.choose_spec.1 hkj n

private lemma extraOf_eq_self (hS : IsExtraRetractible gen retract) {k j : Fin d} (hkj : k ≠ j)
    (n : (retract ({k}ᶜ)).ker) (hn : n.1 ∈ (retract ({j}ᶜ)).range) :
    extraOf hS k j hkj n = n.1 :=
  hS.2.2.choose_spec.2.2.1 hkj n hn

private lemma extraOf_conj_eq_one (hS : IsExtraRetractible gen retract) {k j : Fin d} (hkj : k ≠ j)
    {c : Fin d} (hck : c ≠ k) (n : (retract ({k}ᶜ)).ker) (g : G)
    (hconj : g * n.1 * g⁻¹ ∈ (retract ({k}ᶜ)).ker)
    (hnc : n.1 ∈ (retract ({c}ᶜ)).range) (hgk : g ∈ (retract ({k}ᶜ)).range)
    (hnot : ¬ ∃ x ∈ (retract ({k}ᶜ)).range ⊓ (retract ({j}ᶜ)).range,
      ∃ y ∈ (retract ({k}ᶜ)).range ⊓ (retract ({c}ᶜ)).range, x * y = g) :
    extraOf hS k j hkj ⟨g * n.1 * g⁻¹, hconj⟩ = 1 :=
  hS.2.2.choose_spec.2.2.2.1 hkj hck n g hconj hnc hgk hnot

private lemma extraOf_conj (hS : IsExtraRetractible gen retract) {k j : Fin d} (hkj : k ≠ j)
    (q : G) (n : (retract ({k}ᶜ)).ker) (hconj : q * n.1 * q⁻¹ ∈ (retract ({k}ᶜ)).ker)
    (hqk : q ∈ (retract ({k}ᶜ)).range) (hqj : q ∈ (retract ({j}ᶜ)).range) :
    extraOf hS k j hkj ⟨q * n.1 * q⁻¹, hconj⟩ = q * extraOf hS k j hkj n * q⁻¹ :=
  hS.2.2.choose_spec.2.2.2.2 hkj q n hconj hqk hqj

private lemma conj_inv_mem_ker (retract : Finset (Fin d) → G →* G) (j' : Fin d)
    {n : G} (hn : n ∈ (retract ({j'}ᶜ)).ker) (p : G) :
    p⁻¹ * n * p ∈ (retract ({j'}ᶜ)).ker := by
  simpa [inv_inv] using (MonoidHom.normal_ker (retract ({j'}ᶜ))).conj_mem n hn p⁻¹

private def indCarrier (retract : Finset (Fin d) → G →* G) (j' : Fin d) :
    Subgroup (G → (retract ({j'}ᶜ)).ker) where
  carrier := {φ | ∀ (x p : G), p ∈ (retract ({j'}ᶜ)).range →
    φ (x * p) = ⟨p⁻¹ * (φ x).1 * p, conj_inv_mem_ker retract j' (φ x).2 p⟩}
  one_mem' x p _ := by ext; simp
  mul_mem' {φ₁ φ₂} h₁ h₂ x p hp := by
    ext
    have e₁ := congrArg Subtype.val (h₁ x p hp)
    have e₂ := congrArg Subtype.val (h₂ x p hp)
    change (φ₁ (x * p)).1 * (φ₂ (x * p)).1 = p⁻¹ * ((φ₁ x).1 * (φ₂ x).1) * p
    rw [e₁, e₂]; group
  inv_mem' {φ} h x p hp := by
    ext
    have e := congrArg Subtype.val (h x p hp)
    change ((φ (x * p)).1)⁻¹ = p⁻¹ * ((φ x).1)⁻¹ * p
    rw [e]; group

private def indAct (retract : Finset (Fin d) → G →* G) (j' : Fin d) :
    G →* MulAut (indCarrier retract j') where
  toFun g :=
    { toFun := fun φ ↦ ⟨fun x ↦ φ.1 (g⁻¹ * x), fun x p hp ↦ by
        simpa [mul_assoc] using φ.2 (g⁻¹ * x) p hp⟩
      invFun := fun φ ↦ ⟨fun x ↦ φ.1 (g * x), fun x p hp ↦ by
        simpa [mul_assoc] using φ.2 (g * x) p hp⟩
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun φ ↦ by ext x; simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext φ x; simp
  map_mul' g₁ g₂ := by ext φ x; simp [mul_assoc]

private abbrev IndExt (retract : Finset (Fin d) → G →* G) (j' : Fin d) : Type _ :=
  (indCarrier retract j') ⋊[indAct retract j'] G

private abbrev StepAmb (retract : Finset (Fin d) → G →* G) : Type _ :=
  ∀ p : OffIdx d, IndExt retract (jIdx p)

private noncomputable def diagFun (retract : Finset (Fin d) → G →* G) (j' : Fin d)
    (n : (retract ({j'}ᶜ)).ker) : indCarrier retract j' := by
  classical
  refine ⟨fun x ↦ if x ∈ (retract ({j'}ᶜ)).range then
      ⟨x⁻¹ * n.1 * x, conj_inv_mem_ker retract j' n.2 x⟩
    else 1, fun x p hp ↦ ?_⟩
  have hiff : x * p ∈ (retract ({j'}ᶜ)).range ↔ x ∈ (retract ({j'}ᶜ)).range :=
    (retract ({j'}ᶜ)).range.mul_mem_cancel_right hp
  by_cases hx : x ∈ (retract ({j'}ᶜ)).range
  · have hxp : x * p ∈ (retract ({j'}ᶜ)).range := hiff.mpr hx
    ext; simp only [hx, hxp, ↓reduceIte]; group
  · have hxp : x * p ∉ (retract ({j'}ᶜ)).range := fun h ↦ hx (hiff.mp h)
    ext
    simp only [hx, hxp, ↓reduceIte]
    change (1 : G) = p⁻¹ * 1 * p
    group

private lemma diagFun_val_of_mem (retract : Finset (Fin d) → G →* G)
    {j' : Fin d} {n : (retract ({j'}ᶜ)).ker} {x : G} (hx : x ∈ (retract ({j'}ᶜ)).range) :
    ((diagFun retract j' n).1 x).1 = x⁻¹ * n.1 * x := by
  simp only [diagFun, hx, ↓reduceIte]

private lemma diagFun_val_of_notMem (retract : Finset (Fin d) → G →* G)
    {j' : Fin d} {n : (retract ({j'}ᶜ)).ker} {x : G} (hx : x ∉ (retract ({j'}ᶜ)).range) :
    ((diagFun retract j' n).1 x).1 = 1 := by
  simp only [diagFun, hx, ↓reduceIte]; rfl

private lemma gen_mem_ker (hS : IsExtraRetractible gen retract) (j' : Fin d) :
    gen j' ∈ (retract ({j'}ᶜ)).ker :=
  hS.1.retract_gen_of_notMem (by simp)

private noncomputable def baseInd (hS : IsExtraRetractible gen retract) (j' : Fin d) :
    indCarrier retract j' :=
  diagFun retract j' ⟨gen j', gen_mem_ker hS j'⟩

private lemma baseInd_mul_self (hS : IsExtraRetractible gen retract) (j' : Fin d) :
    baseInd hS j' * baseInd hS j' = 1 := by
  ext x
  by_cases hx : x ∈ (retract ({j'}ᶜ)).range
  · change ((diagFun retract j' ⟨gen j', gen_mem_ker hS j'⟩).1 x).1 *
      ((diagFun retract j' ⟨gen j', gen_mem_ker hS j'⟩).1 x).1 = 1
    rw [diagFun_val_of_mem retract hx]
    calc (x⁻¹ * gen j' * x) * (x⁻¹ * gen j' * x)
        = x⁻¹ * (gen j' * gen j') * x := by group
      _ = 1 := by rw [hS.1.gen_mul_self j']; group
  · change ((diagFun retract j' ⟨gen j', gen_mem_ker hS j'⟩).1 x).1 *
      ((diagFun retract j' ⟨gen j', gen_mem_ker hS j'⟩).1 x).1 = 1
    rw [diagFun_val_of_notMem retract hx, mul_one]

private lemma mul_retract_inv_mem_ker (hS : IsExtraRetractible gen retract) (j' : Fin d) (g : G) :
    g * (retract ({j'}ᶜ) g)⁻¹ ∈ (retract ({j'}ᶜ)).ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, hS.1.retract_retract, Finset.inter_self, mul_inv_cancel]

private noncomputable def diagHom (hS : IsExtraRetractible gen retract) (j' : Fin d) :
    G →* IndExt retract j' where
  toFun g := ⟨diagFun retract j' ⟨g * (retract ({j'}ᶜ) g)⁻¹, mul_retract_inv_mem_ker hS j' g⟩,
    retract ({j'}ᶜ) g⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ (map_one _)
    ext x
    by_cases hx : x ∈ (retract ({j'}ᶜ)).range
    · change ((diagFun retract j' _).1 x).1 = 1
      rw [diagFun_val_of_mem retract hx]; simp
    · exact diagFun_val_of_notMem retract hx
  map_mul' g₁ g₂ := by
    refine SemidirectProduct.ext ?_ (map_mul _ g₁ g₂)
    ext x
    let r₁ := retract ({j'}ᶜ) g₁
    let r₂ := retract ({j'}ᶜ) g₂
    let n₁ : (retract ({j'}ᶜ)).ker := ⟨g₁ * r₁⁻¹, mul_retract_inv_mem_ker hS j' g₁⟩
    let n₂ : (retract ({j'}ᶜ)).ker := ⟨g₂ * r₂⁻¹, mul_retract_inv_mem_ker hS j' g₂⟩
    let n₁₂ : (retract ({j'}ᶜ)).ker :=
      ⟨g₁ * g₂ * (retract ({j'}ᶜ) (g₁ * g₂))⁻¹, mul_retract_inv_mem_ker hS j' (g₁ * g₂)⟩
    change ((diagFun retract j' n₁₂).1 x).1 =
      ((diagFun retract j' n₁).1 x).1 * ((diagFun retract j' n₂).1 (r₁⁻¹ * x)).1
    have hp₁ : r₁ ∈ (retract ({j'}ᶜ)).range := ⟨g₁, rfl⟩
    have hiff : r₁⁻¹ * x ∈ (retract ({j'}ᶜ)).range ↔ x ∈ (retract ({j'}ᶜ)).range :=
      (retract ({j'}ᶜ)).range.mul_mem_cancel_left (Subgroup.inv_mem _ hp₁)
    by_cases hx : x ∈ (retract ({j'}ᶜ)).range
    · have hx' : r₁⁻¹ * x ∈ (retract ({j'}ᶜ)).range := hiff.mpr hx
      rw [diagFun_val_of_mem retract hx, diagFun_val_of_mem retract hx,
        diagFun_val_of_mem retract hx']
      dsimp only [n₁, n₂, n₁₂, r₁, r₂]
      rw [map_mul]; group
    · have hx' : r₁⁻¹ * x ∉ (retract ({j'}ᶜ)).range := fun h ↦ hx (hiff.mp h)
      rw [diagFun_val_of_notMem retract hx, diagFun_val_of_notMem retract hx,
        diagFun_val_of_notMem retract hx', mul_one]

private lemma diagHom_gen_self (hS : IsExtraRetractible gen retract) (j' : Fin d) :
    diagHom hS j' (gen j') = ⟨baseInd hS j', 1⟩ := by
  have hr : retract ({j'}ᶜ) (gen j') = 1 := hS.1.retract_gen_of_notMem (by simp)
  refine SemidirectProduct.ext ?_ hr
  ext x
  simp [diagHom, baseInd, hr]

private lemma diagHom_gen_of_ne (hS : IsExtraRetractible gen retract) (j' u : Fin d)
    (hu : u ≠ j') : diagHom hS j' (gen u) = SemidirectProduct.inr (gen u) := by
  have hr : retract ({j'}ᶜ) (gen u) = gen u := hS.1.retract_gen_of_mem (by simp [hu])
  refine SemidirectProduct.ext ?_ hr
  ext x
  by_cases hx : x ∈ (retract ({j'}ᶜ)).range
  · change ((diagFun retract j' _).1 x).1 = 1
    rw [diagFun_val_of_mem retract hx]; simp [hr]
  · exact diagFun_val_of_notMem retract hx

private lemma permOf_swap_eq_self_of_mem_inf (hS : IsExtraRetractible gen retract)
    {m' j' : Fin d} {q : G}
    (hqm : q ∈ (retract ({m'}ᶜ)).range) (hqj : q ∈ (retract ({j'}ᶜ)).range) :
    permOf hS (Equiv.swap m' j') q = q := by
  have hmem : q ∈ (retract (({m'}ᶜ : Finset (Fin d)) ∩ {j'}ᶜ)).range := by
    rw [← hS.1.range_retract_inf]
    exact ⟨hqm, hqj⟩
  clear hqm hqj
  rw [hS.1.range_retract_eq_closure] at hmem
  induction hmem using Subgroup.closure_induction with
  | mem _ hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    have hum : u ≠ m' := by simpa using (Finset.mem_inter.mp hu).1
    have huj : u ≠ j' := by simpa using (Finset.mem_inter.mp hu).2
    rw [permOf_gen, Equiv.swap_apply_of_ne_of_ne hum huj]
  | one => simp
  | mul _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | inv _ _ ih => simp [ih]

private lemma swap_extraOf_mem_ker (hS : IsExtraRetractible gen retract)
    {m' j' : Fin d} (hmj : m' ≠ j') (μ : (retract ({m'}ᶜ)).ker) :
    permOf hS (Equiv.swap m' j') (extraOf hS m' j' hmj μ) ∈ (retract ({j'}ᶜ)).ker := by
  have hker : retract ({m'}ᶜ) (extraOf hS m' j' hmj μ) = 1 := (extraOf_range hS hmj μ).2
  rw [MonoidHom.mem_ker]
  have hmap : ({m'}ᶜ : Finset (Fin d)).map (Equiv.swap m' j').toEmbedding = {j'}ᶜ :=
    (IsInvolutionRetract.map_compl_singleton (Equiv.swap m' j') m').trans
      (by rw [Equiv.swap_apply_left])
  rw [← hmap, ← hS.1.permHom_retract (permOf_gen hS), hker, map_one]

private noncomputable def offVal (hS : IsExtraRetractible gen retract)
    {m' j' : Fin d} (hmj : m' ≠ j') (n : (retract ({m'}ᶜ)).ker) (x : G) :
    (retract ({j'}ᶜ)).ker := by
  classical
  exact if hx : ∃ y ∈ (retract ({m'}ᶜ)).range, ∃ p ∈ (retract ({j'}ᶜ)).range, y * p = x then
    let y := hx.choose
    let p := hx.choose_spec.2.choose
    let hn' : y⁻¹ * n.1 * y ∈ (retract ({m'}ᶜ)).ker := conj_inv_mem_ker retract m' n.2 y
    let v := permOf hS (Equiv.swap m' j') (extraOf hS m' j' hmj ⟨y⁻¹ * n.1 * y, hn'⟩)
    ⟨p⁻¹ * v * p, conj_inv_mem_ker retract j' (swap_extraOf_mem_ker hS hmj _) p⟩
  else 1

private lemma offVal_val_of_not_exists (hS : IsExtraRetractible gen retract)
    {m' j' : Fin d} (hmj : m' ≠ j') (n : (retract ({m'}ᶜ)).ker) {x : G}
    (hx : ¬ ∃ y ∈ (retract ({m'}ᶜ)).range, ∃ p ∈ (retract ({j'}ᶜ)).range, y * p = x) :
    (offVal hS hmj n x).1 = 1 := by
  simp only [offVal, hx, ↓reduceDIte]; rfl

private lemma offVal_eq_of_mul (hS : IsExtraRetractible gen retract)
    {m' j' : Fin d} (hmj : m' ≠ j') (n : (retract ({m'}ᶜ)).ker)
    {y p : G} (hy : y ∈ (retract ({m'}ᶜ)).range) (hp : p ∈ (retract ({j'}ᶜ)).range) :
    (offVal hS hmj n (y * p)).1 =
      p⁻¹ * permOf hS (Equiv.swap m' j') (extraOf hS m' j' hmj
        ⟨y⁻¹ * n.1 * y, conj_inv_mem_ker retract m' n.2 y⟩) * p := by
  have hx : ∃ y₁ ∈ (retract ({m'}ᶜ)).range, ∃ p₁ ∈ (retract ({j'}ᶜ)).range, y₁ * p₁ = y * p :=
    ⟨y, hy, p, hp, rfl⟩
  simp only [offVal, hx, ↓reduceDIte]
  let y₀ : G := hx.choose
  have hy₀ : y₀ ∈ (retract ({m'}ᶜ)).range := hx.choose_spec.1
  let p₀ : G := hx.choose_spec.2.choose
  have hp₀ : p₀ ∈ (retract ({j'}ᶜ)).range := hx.choose_spec.2.choose_spec.1
  have hyp₀ : y₀ * p₀ = y * p := hx.choose_spec.2.choose_spec.2
  change p₀⁻¹ * permOf hS (Equiv.swap m' j') (extraOf hS m' j' hmj
      ⟨y₀⁻¹ * n.1 * y₀, conj_inv_mem_ker retract m' n.2 y₀⟩) * p₀ = _
  let q : G := y₀⁻¹ * y
  have hq_eq : q = p₀ * p⁻¹ := by
    dsimp only [q]
    calc y₀⁻¹ * y = y₀⁻¹ * (y * p) * p⁻¹ := by group
      _ = y₀⁻¹ * (y₀ * p₀) * p⁻¹ := by rw [← hyp₀]
      _ = p₀ * p⁻¹ := by group
  have hq_m : q ∈ (retract ({m'}ᶜ)).range := Subgroup.mul_mem _ (Subgroup.inv_mem _ hy₀) hy
  have hq_j : q ∈ (retract ({j'}ᶜ)).range := hq_eq ▸ Subgroup.mul_mem _ hp₀ (Subgroup.inv_mem _ hp)
  have hconj_eq : y⁻¹ * n.1 * y = q⁻¹ * (y₀⁻¹ * n.1 * y₀) * q := by
    dsimp only [q]; group
  have hn₀ : y₀⁻¹ * n.1 * y₀ ∈ (retract ({m'}ᶜ)).ker := conj_inv_mem_ker retract m' n.2 y₀
  have hn_q : q⁻¹ * (y₀⁻¹ * n.1 * y₀) * (q⁻¹)⁻¹ ∈ (retract ({m'}ᶜ)).ker := by
    simpa [inv_inv] using conj_inv_mem_ker retract m' hn₀ q
  have hextra : extraOf hS m' j' hmj ⟨y⁻¹ * n.1 * y, conj_inv_mem_ker retract m' n.2 y⟩ =
      q⁻¹ * extraOf hS m' j' hmj ⟨y₀⁻¹ * n.1 * y₀, hn₀⟩ * q := by
    have hsub : (⟨y⁻¹ * n.1 * y, conj_inv_mem_ker retract m' n.2 y⟩ : (retract ({m'}ᶜ)).ker) =
        ⟨q⁻¹ * (y₀⁻¹ * n.1 * y₀) * (q⁻¹)⁻¹, hn_q⟩ := by
      ext; simpa [inv_inv] using hconj_eq
    rw [hsub, extraOf_conj hS hmj q⁻¹ ⟨y₀⁻¹ * n.1 * y₀, hn₀⟩ hn_q
      (Subgroup.inv_mem _ hq_m) (Subgroup.inv_mem _ hq_j), inv_inv]
  rw [hextra, map_mul, map_mul, map_inv, permOf_swap_eq_self_of_mem_inf hS hq_m hq_j]
  have hp₀_eq : p₀ = q * p := by rw [hq_eq]; group
  rw [hp₀_eq]; group

private noncomputable def offFun (hS : IsExtraRetractible gen retract)
    {m' j' : Fin d} (hmj : m' ≠ j') (n : (retract ({m'}ᶜ)).ker) : indCarrier retract j' := by
  refine ⟨offVal hS hmj n, fun x p₁ hp₁ ↦ ?_⟩
  by_cases hx : ∃ y ∈ (retract ({m'}ᶜ)).range, ∃ p ∈ (retract ({j'}ᶜ)).range, y * p = x
  · obtain ⟨y, hy, p, hp, rfl⟩ := hx
    ext
    change (offVal hS hmj n (y * p * p₁)).1 = p₁⁻¹ * (offVal hS hmj n (y * p)).1 * p₁
    have hmul : y * p * p₁ = y * (p * p₁) := mul_assoc y p p₁
    rw [hmul, offVal_eq_of_mul hS hmj n hy (Subgroup.mul_mem _ hp hp₁),
      offVal_eq_of_mul hS hmj n hy hp]
    group
  · have hxp : ¬ ∃ y ∈ (retract ({m'}ᶜ)).range, ∃ p ∈ (retract ({j'}ᶜ)).range, y * p = x * p₁ := by
      rintro ⟨y, hy, p, hp, hEq⟩
      refine hx ⟨y, hy, p * p₁⁻¹, Subgroup.mul_mem _ hp (Subgroup.inv_mem _ hp₁), ?_⟩
      calc y * (p * p₁⁻¹) = (y * p) * p₁⁻¹ := by group
        _ = (x * p₁) * p₁⁻¹ := by rw [hEq]
        _ = x := by group
    ext
    change (offVal hS hmj n (x * p₁)).1 = p₁⁻¹ * (offVal hS hmj n x).1 * p₁
    rw [offVal_val_of_not_exists hS hmj n hxp, offVal_val_of_not_exists hS hmj n hx]
    group

private noncomputable def offHom (hS : IsExtraRetractible gen retract)
    {m' j' : Fin d} (hmj : m' ≠ j') : G →* IndExt retract j' where
  toFun g := ⟨offFun hS hmj ⟨g * (retract ({m'}ᶜ) g)⁻¹, mul_retract_inv_mem_ker hS m' g⟩,
    retract ({m'}ᶜ) g⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ (map_one _)
    ext x
    let n₁ : (retract ({m'}ᶜ)).ker := ⟨1 * (retract ({m'}ᶜ) 1)⁻¹, mul_retract_inv_mem_ker hS m' 1⟩
    by_cases hx : ∃ y ∈ (retract ({m'}ᶜ)).range, ∃ p ∈ (retract ({j'}ᶜ)).range, y * p = x
    · obtain ⟨y, hy, p, hp, rfl⟩ := hx
      change (offVal hS hmj n₁ (y * p)).1 = 1
      rw [offVal_eq_of_mul hS hmj n₁ hy hp]
      have h1 : (⟨y⁻¹ * n₁.1 * y, conj_inv_mem_ker retract m' n₁.2 y⟩ :
          (retract ({m'}ᶜ)).ker) = 1 := by ext; simp [n₁]
      rw [h1, map_one, map_one]; group
    · exact offVal_val_of_not_exists hS hmj n₁ hx
  map_mul' g₁ g₂ := by
    refine SemidirectProduct.ext ?_ (map_mul _ g₁ g₂)
    ext x
    symm
    let h₁ := retract ({m'}ᶜ) g₁
    let h₂ := retract ({m'}ᶜ) g₂
    have hh₁ : h₁ ∈ (retract ({m'}ᶜ)).range := ⟨g₁, rfl⟩
    let n₁ : (retract ({m'}ᶜ)).ker := ⟨g₁ * h₁⁻¹, mul_retract_inv_mem_ker hS m' g₁⟩
    let n₂ : (retract ({m'}ᶜ)).ker := ⟨g₂ * h₂⁻¹, mul_retract_inv_mem_ker hS m' g₂⟩
    let n₁₂ : (retract ({m'}ᶜ)).ker :=
      ⟨g₁ * g₂ * (retract ({m'}ᶜ) (g₁ * g₂))⁻¹, mul_retract_inv_mem_ker hS m' (g₁ * g₂)⟩
    change (offVal hS hmj n₁ x).1 * (offVal hS hmj n₂ (h₁⁻¹ * x)).1 = (offVal hS hmj n₁₂ x).1
    by_cases hx : ∃ y ∈ (retract ({m'}ᶜ)).range, ∃ p ∈ (retract ({j'}ᶜ)).range, y * p = x
    · obtain ⟨y, hy, p, hp, rfl⟩ := hx
      have hshift : h₁⁻¹ * (y * p) = (h₁⁻¹ * y) * p := (mul_assoc _ _ _).symm
      rw [hshift, offVal_eq_of_mul hS hmj n₁ hy hp,
        offVal_eq_of_mul hS hmj n₂ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₁) hy) hp,
        offVal_eq_of_mul hS hmj n₁₂ hy hp]
      have hsub : (⟨y⁻¹ * n₁₂.1 * y, conj_inv_mem_ker retract m' n₁₂.2 y⟩ :
          (retract ({m'}ᶜ)).ker) =
          ⟨y⁻¹ * n₁.1 * y, conj_inv_mem_ker retract m' n₁.2 y⟩ *
            ⟨(h₁⁻¹ * y)⁻¹ * n₂.1 * (h₁⁻¹ * y), conj_inv_mem_ker retract m' n₂.2 (h₁⁻¹ * y)⟩ := by
        ext
        change y⁻¹ * (g₁ * g₂ * (retract ({m'}ᶜ) (g₁ * g₂))⁻¹) * y =
          (y⁻¹ * (g₁ * h₁⁻¹) * y) * ((h₁⁻¹ * y)⁻¹ * (g₂ * h₂⁻¹) * (h₁⁻¹ * y))
        rw [map_mul]; dsimp only [h₁, h₂]; group
      rw [hsub, map_mul, map_mul]; group
    · have hx' : ¬ ∃ y ∈ (retract ({m'}ᶜ)).range, ∃ p ∈ (retract ({j'}ᶜ)).range,
          y * p = h₁⁻¹ * x := by
        rintro ⟨y, hy, p, hp, hEq⟩
        refine hx ⟨h₁ * y, Subgroup.mul_mem _ hh₁ hy, p, hp, ?_⟩
        calc (h₁ * y) * p = h₁ * (y * p) := by group
          _ = h₁ * (h₁⁻¹ * x) := by rw [hEq]
          _ = x := by group
      rw [offVal_val_of_not_exists hS hmj n₁ hx, offVal_val_of_not_exists hS hmj n₂ hx',
        offVal_val_of_not_exists hS hmj n₁₂ hx, mul_one]

private lemma offHom_gen_self (hS : IsExtraRetractible gen retract) {m' j' : Fin d}
    (hmj : m' ≠ j') : offHom hS hmj (gen m') = ⟨baseInd hS j', 1⟩ := by
  have hr : retract ({m'}ᶜ) (gen m') = 1 := hS.1.retract_gen_of_notMem (by simp)
  refine SemidirectProduct.ext ?_ hr
  ext x
  let n₀ : (retract ({m'}ᶜ)).ker :=
    ⟨gen m' * (retract ({m'}ᶜ) (gen m'))⁻¹, mul_retract_inv_mem_ker hS m' (gen m')⟩
  have hn₀_val : n₀.1 = gen m' := by simp [n₀, hr]
  have hgen_j : gen m' ∈ (retract ({j'}ᶜ)).range :=
    hS.1.mem_range_retract_iff.mpr (hS.1.retract_gen_of_mem (by simp [hmj]))
  change (offVal hS hmj n₀ x).1 = ((diagFun retract j' ⟨gen j', gen_mem_ker hS j'⟩).1 x).1
  by_cases hx : ∃ y ∈ (retract ({m'}ᶜ)).range, ∃ p ∈ (retract ({j'}ᶜ)).range, y * p = x
  · obtain ⟨y, hy, p, hp, rfl⟩ := hx
    rw [offVal_eq_of_mul hS hmj n₀ hy hp]
    by_cases hyj : y ∈ (retract ({j'}ᶜ)).range
    · have hyp : y * p ∈ (retract ({j'}ᶜ)).range := Subgroup.mul_mem _ hyj hp
      have hconj_j : y⁻¹ * n₀.1 * y ∈ (retract ({j'}ᶜ)).range := by
        rw [hn₀_val]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hyj) hgen_j) hyj
      rw [extraOf_eq_self hS hmj ⟨y⁻¹ * n₀.1 * y, conj_inv_mem_ker retract m' n₀.2 y⟩ hconj_j,
        diagFun_val_of_mem retract hyp]
      have hswap_y : permOf hS (Equiv.swap m' j') y = y :=
        permOf_swap_eq_self_of_mem_inf hS hy hyj
      simp only [hn₀_val, map_mul, map_inv, hswap_y, permOf_gen, Equiv.swap_apply_left]
      group
    · have hyp : y * p ∉ (retract ({j'}ᶜ)).range := fun h ↦
        hyj (by simpa [mul_assoc] using Subgroup.mul_mem _ h (Subgroup.inv_mem _ hp))
      have hnot_prod : ¬ ∃ u ∈ (retract ({m'}ᶜ)).range ⊓ (retract ({j'}ᶜ)).range,
          ∃ v ∈ (retract ({m'}ᶜ)).range ⊓ (retract ({j'}ᶜ)).range, u * v = y⁻¹ := by
        rintro ⟨u, hu, v, hv, huv⟩
        have hy_inv : y⁻¹ ∈ (retract ({j'}ᶜ)).range := huv ▸ Subgroup.mul_mem _ hu.2 hv.2
        exact hyj (inv_inv y ▸ Subgroup.inv_mem _ hy_inv)
      have hconj_eq : y⁻¹ * n₀.1 * y = y⁻¹ * gen m' * (y⁻¹)⁻¹ := by
        rw [hn₀_val, inv_inv]
      have hgen_conj : y⁻¹ * gen m' * (y⁻¹)⁻¹ ∈ (retract ({m'}ᶜ)).ker := by
        simpa [inv_inv] using conj_inv_mem_ker retract m' (gen_mem_ker hS m') y
      have hsub : (⟨y⁻¹ * n₀.1 * y, conj_inv_mem_ker retract m' n₀.2 y⟩ :
          (retract ({m'}ᶜ)).ker) = ⟨y⁻¹ * gen m' * (y⁻¹)⁻¹, hgen_conj⟩ := by
        ext; exact hconj_eq
      rw [hsub, extraOf_conj_eq_one hS hmj hmj.symm ⟨gen m', gen_mem_ker hS m'⟩ y⁻¹
        hgen_conj hgen_j (Subgroup.inv_mem _ hy) hnot_prod, map_one,
        diagFun_val_of_notMem retract hyp]
      group
  · have hxj : x ∉ (retract ({j'}ᶜ)).range := fun h ↦ hx ⟨1, Subgroup.one_mem _, x, h, one_mul x⟩
    rw [offVal_val_of_not_exists hS hmj n₀ hx, diagFun_val_of_notMem retract hxj]

private lemma offHom_gen_of_ne (hS : IsExtraRetractible gen retract) {m' j' : Fin d}
    (hmj : m' ≠ j') (u : Fin d) (hu : u ≠ m') :
    offHom hS hmj (gen u) = SemidirectProduct.inr (gen u) := by
  have hr : retract ({m'}ᶜ) (gen u) = gen u := hS.1.retract_gen_of_mem (by simp [hu])
  refine SemidirectProduct.ext ?_ hr
  ext x
  let n₀ : (retract ({m'}ᶜ)).ker :=
    ⟨gen u * (retract ({m'}ᶜ) (gen u))⁻¹, mul_retract_inv_mem_ker hS m' (gen u)⟩
  have hn₀ : n₀ = 1 := by ext; simp [n₀, hr]
  change (offVal hS hmj n₀ x).1 = 1
  by_cases hx : ∃ y ∈ (retract ({m'}ᶜ)).range, ∃ p ∈ (retract ({j'}ᶜ)).range, y * p = x
  · obtain ⟨y, hy, p, hp, rfl⟩ := hx
    rw [offVal_eq_of_mul hS hmj n₀ hy hp]
    have h1 : (⟨y⁻¹ * n₀.1 * y, conj_inv_mem_ker retract m' n₀.2 y⟩ :
        (retract ({m'}ᶜ)).ker) = 1 := by ext; simp [hn₀]
    rw [h1, map_one, map_one]; group
  · exact offVal_val_of_not_exists hS hmj n₀ hx

private noncomputable def rawStepGen (hS : IsExtraRetractible gen retract)
    (i : Fin (d + 1)) : StepAmb retract :=
  fun p ↦
    if hik : i = p.1.1 then
      ⟨baseInd hS (jIdx p), 1⟩
    else
      SemidirectProduct.inr (gen ((finSuccAboveEquiv p.1.1).symm ⟨i, hik⟩))

private lemma rawStepGen_mul_self (hS : IsExtraRetractible gen retract) (i : Fin (d + 1)) :
    rawStepGen hS i * rawStepGen hS i = 1 := by
  ext p : 1
  simp only [Pi.mul_apply, Pi.one_apply, rawStepGen]
  split_ifs with hik
  · refine SemidirectProduct.ext ?_ (mul_one 1)
    change baseInd hS (jIdx p) * (indAct retract (jIdx p) 1) (baseInd hS (jIdx p)) = 1
    rw [map_one, MulAut.one_apply, baseInd_mul_self]
  · rw [← map_mul, hS.1.gen_mul_self, map_one]

private noncomputable abbrev StepGroup (hS : IsExtraRetractible gen retract) : Type _ :=
  ↥(Subgroup.closure (Set.range (rawStepGen hS)))

private noncomputable def stepGen (hS : IsExtraRetractible gen retract)
    (i : Fin (d + 1)) : StepGroup hS :=
  ⟨rawStepGen hS i, Subgroup.subset_closure ⟨i, rfl⟩⟩

private lemma stepGroup_hom_ext {M : Type*} [Group M] {hS : IsExtraRetractible gen retract}
    {φ ψ : StepGroup hS →* M} (h : ∀ i : Fin (d + 1), φ (stepGen hS i) = ψ (stepGen hS i)) :
    φ = ψ := by
  refine MonoidHom.ext fun ⟨x, hx⟩ ↦ ?_
  induction hx using Subgroup.closure_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | one => exact (map_one φ).trans (map_one ψ).symm
  | mul a b ha hb iha ihb =>
    exact (map_mul φ ⟨a, ha⟩ ⟨b, hb⟩).trans
      ((congrArg₂ (· * ·) iha ihb).trans (map_mul ψ ⟨a, ha⟩ ⟨b, hb⟩).symm)
  | inv a ha iha =>
    exact (map_inv φ ⟨a, ha⟩).trans ((congrArg Inv.inv iha).trans (map_inv ψ ⟨a, ha⟩).symm)

private noncomputable def stepProj (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    (m : Fin (d + 1)) : StepGroup hS →* G :=
  let j := otherFin hd m
  SemidirectProduct.rightHom.comp ((Pi.evalMonoidHom (fun p : OffIdx d ↦ IndExt retract (jIdx p))
    ⟨(m, j.1), j.2⟩).comp (Subgroup.subtype _))

private lemma stepProj_stepGen_self (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    (m : Fin (d + 1)) : stepProj hS hd m (stepGen hS m) = 1 := by
  simp [stepProj, stepGen, rawStepGen]

private lemma stepProj_stepGen_of_ne (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    (m i : Fin (d + 1)) (him : i ≠ m) :
    stepProj hS hd m (stepGen hS i) = gen ((finSuccAboveEquiv m).symm ⟨i, him⟩) := by
  simp [stepProj, stepGen, rawStepGen, him]

private lemma stepRight_eq_stepProj (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    (p : OffIdx d) (g' : StepGroup hS) :
    (g'.1 p).right = stepProj hS hd p.1.1 g' := by
  let φ : StepGroup hS →* G :=
    SemidirectProduct.rightHom.comp ((Pi.evalMonoidHom (fun q : OffIdx d ↦ IndExt retract (jIdx q))
      p).comp (Subgroup.subtype _))
  suffices hEq : φ = stepProj hS hd p.1.1 from DFunLike.congr_fun hEq g'
  refine stepGroup_hom_ext fun i ↦ ?_
  by_cases hik : i = p.1.1
  · rw [hik, stepProj_stepGen_self]
    simp [φ, stepGen, rawStepGen]
  · rw [stepProj_stepGen_of_ne hS hd p.1.1 i hik]
    simp [φ, stepGen, rawStepGen, hik]

private noncomputable def stepSecCoord (hS : IsExtraRetractible gen retract)
    (m : Fin (d + 1)) (p : OffIdx d) : G →* IndExt retract (jIdx p) :=
  if hmk : m = p.1.1 then
    SemidirectProduct.inr
  else if hmj : m = p.1.2 then
    (diagHom hS (jIdx p)).comp (permOf hS (swapSubEquiv m p.1.1 hmk))
  else
    have hm_ne_j : (finSuccAboveEquiv p.1.1).symm ⟨m, hmk⟩ ≠ jIdx p := by
      intro hEq
      have hv := congrArg (fun u ↦ (finSuccAboveEquiv p.1.1 u).1) hEq
      simp only [jIdx, Equiv.apply_symm_apply] at hv
      exact hmj hv
    (offHom hS hm_ne_j).comp (permOf hS (swapSubEquiv m p.1.1 hmk))

private noncomputable def stepSecAmb (hS : IsExtraRetractible gen retract)
    (m : Fin (d + 1)) : G →* StepAmb retract :=
  MonoidHom.pi fun p ↦ stepSecCoord hS m p

private lemma stepSecAmb_gen (hS : IsExtraRetractible gen retract)
    (m : Fin (d + 1)) (u : Fin d) :
    stepSecAmb hS m (gen u) = rawStepGen hS (finSuccAboveEquiv m u).1 := by
  ext p : 1
  let i : Fin (d + 1) := (finSuccAboveEquiv m u).1
  have him : i ≠ m := (finSuccAboveEquiv m u).2
  have hu_eq : u = (finSuccAboveEquiv m).symm ⟨i, him⟩ := by simp [i]
  change stepSecCoord hS m p (gen u) = rawStepGen hS i p
  simp only [stepSecCoord]
  split_ifs with hmk hmj
  · subst hmk
    simp [rawStepGen, him, ← hu_eq]
  · by_cases hik : i = p.1.1
    · have hswap : swapSubEquiv m p.1.1 hmk u = jIdx p := by
        have harg : u = (finSuccAboveEquiv m).symm ⟨p.1.1, Ne.symm hmk⟩ := by simp [hu_eq, hik]
        have hrhs : (finSuccAboveEquiv p.1.1).symm ⟨m, hmk⟩ = jIdx p := by simp [jIdx, hmj]
        exact (congrArg (swapSubEquiv m p.1.1 hmk) harg).trans
          ((swapSubEquiv_apply_other m p.1.1 hmk).trans hrhs)
      simp [permOf_gen, hswap, diagHom_gen_self, rawStepGen, hik]
    · have hswap : swapSubEquiv m p.1.1 hmk u = (finSuccAboveEquiv p.1.1).symm ⟨i, hik⟩ := by
        rw [hu_eq]
        exact swapSubEquiv_apply_of_ne m p.1.1 hmk i him hik
      have hne_j : (finSuccAboveEquiv p.1.1).symm ⟨i, hik⟩ ≠ jIdx p := by
        intro hEq
        have hv := congrArg (fun v ↦ (finSuccAboveEquiv p.1.1 v).1) hEq
        simp only [jIdx, Equiv.apply_symm_apply] at hv
        exact him (hv.trans hmj.symm)
      simp [permOf_gen, hswap, diagHom_gen_of_ne hS (jIdx p) _ hne_j, rawStepGen, hik]
  · by_cases hik : i = p.1.1
    · have hswap : swapSubEquiv m p.1.1 hmk u = (finSuccAboveEquiv p.1.1).symm ⟨m, hmk⟩ := by
        have harg : u = (finSuccAboveEquiv m).symm ⟨p.1.1, Ne.symm hmk⟩ := by simp [hu_eq, hik]
        exact (congrArg (swapSubEquiv m p.1.1 hmk) harg).trans
          (swapSubEquiv_apply_other m p.1.1 hmk)
      simp [permOf_gen, hswap, offHom_gen_self, rawStepGen, hik]
    · have hswap : swapSubEquiv m p.1.1 hmk u = (finSuccAboveEquiv p.1.1).symm ⟨i, hik⟩ := by
        rw [hu_eq]
        exact swapSubEquiv_apply_of_ne m p.1.1 hmk i him hik
      have hne_m : (finSuccAboveEquiv p.1.1).symm ⟨i, hik⟩ ≠
          (finSuccAboveEquiv p.1.1).symm ⟨m, hmk⟩ := by
        intro hEq
        have hv := congrArg (fun v ↦ (finSuccAboveEquiv p.1.1 v).1) hEq
        simp only [Equiv.apply_symm_apply] at hv
        exact him hv
      simp [permOf_gen, hswap, offHom_gen_of_ne hS _ _ hne_m, rawStepGen, hik]

private noncomputable def stepSec (hS : IsExtraRetractible gen retract)
    (m : Fin (d + 1)) : G →* StepGroup hS :=
  (stepSecAmb hS m).codRestrict (Subgroup.closure (Set.range (rawStepGen hS))) fun g ↦ by
    have hg : g ∈ (⊤ : Subgroup G) := Subgroup.mem_top g
    rw [← hS.1.closure_gen] at hg
    induction hg using Subgroup.closure_induction with
    | mem _ hy =>
      obtain ⟨u, rfl⟩ := hy
      rw [stepSecAmb_gen]
      exact Subgroup.subset_closure ⟨(finSuccAboveEquiv m u).1, rfl⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
    | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

private lemma stepSec_gen (hS : IsExtraRetractible gen retract)
    (m : Fin (d + 1)) (u : Fin d) :
    stepSec hS m (gen u) = stepGen hS (finSuccAboveEquiv m u).1 :=
  Subtype.ext (stepSecAmb_gen hS m u)

private lemma stepProj_stepSec (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    (m : Fin (d + 1)) (g : G) : stepProj hS hd m (stepSec hS m g) = g := by
  have hHom : (stepProj hS hd m).comp (stepSec hS m) = MonoidHom.id G := by
    refine hS.1.hom_ext fun u ↦ ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, stepSec_gen]
    rw [stepProj_stepGen_of_ne hS hd m (finSuccAboveEquiv m u).1 (finSuccAboveEquiv m u).2]
    simp
  exact DFunLike.congr_fun hHom g

private lemma stepSec_injective (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    (m : Fin (d + 1)) : Function.Injective (stepSec hS m) :=
  Function.LeftInverse.injective (stepProj_stepSec hS hd m)

private noncomputable def stepRetract (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    (A : Finset (Fin (d + 1))) : StepGroup hS →* StepGroup hS := by
  classical
  exact if hA : A = Finset.univ then
    MonoidHom.id (StepGroup hS)
  else
    let m := missingCoord hA
    let A₀ : Finset (Fin d) := Finset.univ.filter fun u ↦ (finSuccAboveEquiv m u).1 ∈ A
    (stepSec hS m).comp ((retract A₀).comp (stepProj hS hd m))

private lemma stepRetract_stepGen_of_mem (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    {A : Finset (Fin (d + 1))} {i : Fin (d + 1)} (hi : i ∈ A) :
    stepRetract hS hd A (stepGen hS i) = stepGen hS i := by
  classical
  simp only [stepRetract]
  split_ifs with hA
  · rfl
  · let m := missingCoord hA
    have hm : m ∉ A := missingCoord_notMem hA
    have him : i ≠ m := fun hEq ↦ hm (hEq ▸ hi)
    let u : Fin d := (finSuccAboveEquiv m).symm ⟨i, him⟩
    have huA : u ∈ Finset.univ.filter (fun v ↦ (finSuccAboveEquiv m v).1 ∈ A) := by
      simp [u, hi]
    change stepSec hS m (retract _ (stepProj hS hd m (stepGen hS i))) = stepGen hS i
    rw [stepProj_stepGen_of_ne hS hd m i him, hS.1.retract_gen_of_mem huA, stepSec_gen]
    simp [u]

private lemma stepRetract_stepGen_of_notMem (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    {A : Finset (Fin (d + 1))} {i : Fin (d + 1)} (hi : i ∉ A) :
    stepRetract hS hd A (stepGen hS i) = 1 := by
  classical
  have hA : A ≠ Finset.univ := fun hEq ↦ hi (hEq ▸ Finset.mem_univ i)
  simp only [stepRetract, hA, ↓reduceDIte]
  let m := missingCoord hA
  by_cases him : i = m
  · rw [him]
    change stepSec hS m (retract _ (stepProj hS hd m (stepGen hS m))) = 1
    rw [stepProj_stepGen_self, map_one, map_one]
  · let u : Fin d := (finSuccAboveEquiv m).symm ⟨i, him⟩
    have huA : u ∉ Finset.univ.filter (fun v ↦ (finSuccAboveEquiv m v).1 ∈ A) := by
      simp [u, hi]
    change stepSec hS m (retract _ (stepProj hS hd m (stepGen hS i))) = 1
    rw [stepProj_stepGen_of_ne hS hd m i him, hS.1.retract_gen_of_notMem huA, map_one]

private lemma stepRetract_compl_singleton (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    (k : Fin (d + 1)) :
    stepRetract hS hd ({k}ᶜ) = (stepSec hS k).comp (stepProj hS hd k) := by
  refine stepGroup_hom_ext fun i ↦ ?_
  by_cases hik : i = k
  · rw [hik]
    have hnot : k ∉ ({k}ᶜ : Finset (Fin (d + 1))) := by simp
    simp [stepRetract_stepGen_of_notMem hS hd hnot, stepProj_stepGen_self]
  · have hmem : i ∈ ({k}ᶜ : Finset (Fin (d + 1))) := by simp [hik]
    simp [stepRetract_stepGen_of_mem hS hd hmem, stepProj_stepGen_of_ne hS hd k i hik, stepSec_gen]

private lemma mem_stepFacet_iff (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    {k : Fin (d + 1)} {g' : StepGroup hS} :
    g' ∈ (stepRetract hS hd ({k}ᶜ)).range ↔ g' ∈ (stepSec hS k).range := by
  rw [stepRetract_compl_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨stepProj hS hd k x, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨stepSec hS k g, by rw [MonoidHom.comp_apply, stepProj_stepSec]⟩

private lemma mem_stepFacetKer_iff (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    {k : Fin (d + 1)} {g' : StepGroup hS} :
    g' ∈ (stepRetract hS hd ({k}ᶜ)).ker ↔ stepProj hS hd k g' = 1 := by
  rw [MonoidHom.mem_ker, stepRetract_compl_singleton, MonoidHom.comp_apply]
  exact ⟨fun h ↦ stepSec_injective hS hd k (h.trans (map_one _).symm), fun h ↦ by rw [h, map_one]⟩

private lemma stepSec_mem_stepFacet_of_mem_facet (hS : IsExtraRetractible gen retract)
    (hd : 1 ≤ d) {j q : Fin (d + 1)} (hqj : q ≠ j) {w : G}
    (hw : w ∈ (retract ({(finSuccAboveEquiv j).symm ⟨q, hqj⟩}ᶜ)).range) :
    stepSec hS j w ∈ (stepRetract hS hd ({q}ᶜ)).range := by
  rw [hS.1.range_retract_eq_closure] at hw
  induction hw using Subgroup.closure_induction with
  | mem _ hz =>
    obtain ⟨u, hu, rfl⟩ := hz
    have huq : (finSuccAboveEquiv j u).1 ≠ q := by
      intro hEq
      have hu_ne : u ≠ (finSuccAboveEquiv j).symm ⟨q, hqj⟩ := by simpa using hu
      refine hu_ne ((finSuccAboveEquiv j).injective (Subtype.ext ?_))
      simpa using hEq
    rw [stepSec_gen]
    exact ⟨stepGen hS (finSuccAboveEquiv j u).1, stepRetract_stepGen_of_mem hS hd (by simp [huq])⟩
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
  | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

private noncomputable def permIndExt (hS : IsExtraRetractible gen retract)
    (π : Equiv.Perm (Fin d)) (u v : Fin d) (huv : π u = v) :
    IndExt retract u →* IndExt retract v := by
  refine SemidirectProduct.map
    { toFun := fun φ ↦ ⟨fun x ↦ ⟨permOf hS π (φ.1 (permOf hS π⁻¹ x)).1, ?_⟩, ?_⟩
      map_one' := by ext x; simp
      map_mul' := fun φ₁ φ₂ ↦ by ext x; simp }
    (permOf hS π)
    (fun g ↦ ?_)
  · subst huv
    have hker : retract ({u}ᶜ) (φ.1 (permOf hS π⁻¹ x)).1 = 1 := (φ.1 (permOf hS π⁻¹ x)).2
    rw [MonoidHom.mem_ker, ← IsInvolutionRetract.map_compl_singleton π u,
      ← hS.1.permHom_retract (permOf_gen hS), hker, map_one]
  · subst huv
    intro x p hp
    have hp' : permOf hS π⁻¹ p ∈ (retract ({u}ᶜ)).range := by
      have hp_mem : permOf hS π (permOf hS π⁻¹ p) ∈ (retract ({π u}ᶜ)).range := by
        rwa [hS.1.permHom_apply_symm (permOf_gen hS)]
      exact (hS.1.permHom_mem_facet_iff (permOf_gen hS) π).mp hp_mem
    ext
    have heq := congrArg Subtype.val (φ.2 (permOf hS π⁻¹ x) (permOf hS π⁻¹ p) hp')
    change permOf hS π (φ.1 (permOf hS π⁻¹ (x * p))).1 =
      p⁻¹ * permOf hS π (φ.1 (permOf hS π⁻¹ x)).1 * p
    rw [map_mul, heq, map_mul, map_mul, map_inv, hS.1.permHom_apply_symm (permOf_gen hS)]
  · ext φ x
    simp [indAct, hS.1.permHom_symm_apply (permOf_gen hS)]

private noncomputable def stepPermAmb (hS : IsExtraRetractible gen retract)
    (σ : Equiv.Perm (Fin (d + 1))) : StepAmb retract →* StepAmb retract where
  toFun F p :=
    let p₀ : OffIdx d := ⟨(σ⁻¹ p.1.1, σ⁻¹ p.1.2), fun h ↦ p.2 (σ⁻¹.injective h)⟩
    permIndExt hS (permSubEquiv σ p.1.1) (jIdx p₀) (jIdx p) (permSubEquiv_jIdx σ p) (F p₀)
  map_one' := by ext p : 1; exact map_one _
  map_mul' F₁ F₂ := by ext p : 1; exact map_mul _ _ _

private lemma stepPermAmb_rawStepGen (hS : IsExtraRetractible gen retract)
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin (d + 1)) :
    stepPermAmb hS σ (rawStepGen hS i) = rawStepGen hS (σ i) := by
  ext p : 1
  let p₀ : OffIdx d := ⟨(σ⁻¹ p.1.1, σ⁻¹ p.1.2), fun h ↦ p.2 (σ⁻¹.injective h)⟩
  let π : Equiv.Perm (Fin d) := permSubEquiv σ p.1.1
  have hj : π (jIdx p₀) = jIdx p := permSubEquiv_jIdx σ p
  change permIndExt hS π (jIdx p₀) (jIdx p) hj (rawStepGen hS i p₀) = rawStepGen hS (σ i) p
  by_cases hik : σ i = p.1.1
  · have hi0 : i = p₀.1.1 := by simp [p₀, ← hik]
    have hL : rawStepGen hS i p₀ = ⟨baseInd hS (jIdx p₀), 1⟩ := by simp [rawStepGen, hi0]
    have hR_eq : rawStepGen hS (σ i) p = ⟨baseInd hS (jIdx p), 1⟩ := by simp [rawStepGen, hik]
    rw [hL, hR_eq]
    refine SemidirectProduct.ext ?_ (map_one _)
    ext x
    have hmem : permOf hS π⁻¹ x ∈ (retract ({jIdx p₀}ᶜ)).range ↔
        x ∈ (retract ({jIdx p}ᶜ)).range := by
      rw [← hj, ← hS.1.permHom_mem_facet_iff (permOf_gen hS) π,
        hS.1.permHom_apply_symm (permOf_gen hS)]
    by_cases hx : x ∈ (retract ({jIdx p}ᶜ)).range
    · have hx0 : permOf hS π⁻¹ x ∈ (retract ({jIdx p₀}ᶜ)).range := hmem.mpr hx
      change permOf hS π ((diagFun retract (jIdx p₀) ⟨gen (jIdx p₀), _⟩).1 (permOf hS π⁻¹ x)).1 =
        ((diagFun retract (jIdx p) ⟨gen (jIdx p), _⟩).1 x).1
      rw [diagFun_val_of_mem retract hx0, diagFun_val_of_mem retract hx]
      simp [permOf_gen, hS.1.permHom_apply_symm (permOf_gen hS), hj]
    · have hx0 : permOf hS π⁻¹ x ∉ (retract ({jIdx p₀}ᶜ)).range := fun h ↦ hx (hmem.mp h)
      change permOf hS π ((diagFun retract (jIdx p₀) ⟨gen (jIdx p₀), _⟩).1 (permOf hS π⁻¹ x)).1 =
        ((diagFun retract (jIdx p) ⟨gen (jIdx p), _⟩).1 x).1
      rw [diagFun_val_of_notMem retract hx0, diagFun_val_of_notMem retract hx, map_one]
  · have hi0 : i ≠ p₀.1.1 := fun hEq ↦ hik (by simpa [p₀] using congrArg σ hEq)
    have hL : rawStepGen hS i p₀ =
        SemidirectProduct.inr (gen ((finSuccAboveEquiv p₀.1.1).symm ⟨i, hi0⟩)) := by
      simp [rawStepGen, hi0]
    have hR_eq : rawStepGen hS (σ i) p =
        SemidirectProduct.inr (gen ((finSuccAboveEquiv p.1.1).symm ⟨σ i, hik⟩)) := by
      simp [rawStepGen, hik]
    rw [hL, hR_eq]
    have hπu : π ((finSuccAboveEquiv p₀.1.1).symm ⟨i, hi0⟩) =
        (finSuccAboveEquiv p.1.1).symm ⟨σ i, hik⟩ := by
      apply (finSuccAboveEquiv p.1.1).injective
      ext
      simp [π, permSubEquiv, p₀]
    simp [permIndExt, SemidirectProduct.map_inr, permOf_gen, hπu]

private noncomputable def stepPermHom (hS : IsExtraRetractible gen retract)
    (σ : Equiv.Perm (Fin (d + 1))) : StepGroup hS →* StepGroup hS :=
  ((stepPermAmb hS σ).comp (Subgroup.subtype _)).codRestrict
    (Subgroup.closure (Set.range (rawStepGen hS))) fun ⟨x, hx⟩ ↦ by
      dsimp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
      induction hx using Subgroup.closure_induction with
      | mem _ hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [stepPermAmb_rawStepGen]
        exact Subgroup.subset_closure ⟨σ i, rfl⟩
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
      | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

private noncomputable def stepExtraRetract (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    (k j : Fin (d + 1)) (hkj : k ≠ j) :
    (stepRetract hS hd ({k}ᶜ)).ker →* StepGroup hS where
  toFun n :=
    stepSec hS j (permOf hS (swapSubEquiv k j hkj) (((n.1.1 ⟨(k, j), hkj⟩).left.1 1).1))
  map_one' := by simp
  map_mul' n₁ n₂ := by
    let p : OffIdx d := ⟨(k, j), hkj⟩
    have hr₁ : (n₁.1.1 p).right = 1 := by
      rw [stepRight_eq_stepProj hS hd p n₁.1]
      exact (mem_stepFacetKer_iff hS hd).mp n₁.2
    have hmul : ((n₁ * n₂).1.1 p).left = (n₁.1.1 p).left * (n₂.1.1 p).left := by
      change ((n₁.1.1 p) * (n₂.1.1 p)).left = _
      rw [SemidirectProduct.mul_left, hr₁, map_one, MulAut.one_apply]
    have hval : (((n₁ * n₂).1.1 p).left.1 1).1 =
        (((n₁.1.1 p).left.1 1).1) * (((n₂.1.1 p).left.1 1).1) :=
      congrArg (fun φ : indCarrier retract (jIdx p) ↦ (φ.1 1).1) hmul
    rw [hval, map_mul, map_mul]

private lemma stepProj_stepSec_of_ne (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    {k c : Fin (d + 1)} (hck : c ≠ k) (g : G) :
    stepProj hS hd k (stepSec hS c g) =
      permOf hS (swapSubEquiv c k hck)
        (retract ({(finSuccAboveEquiv c).symm ⟨k, hck.symm⟩}ᶜ) g) := by
  have hHom : (stepProj hS hd k).comp (stepSec hS c) =
      (permOf hS (swapSubEquiv c k hck)).comp
        (retract ({(finSuccAboveEquiv c).symm ⟨k, hck.symm⟩}ᶜ)) := by
    refine hS.1.hom_ext fun u ↦ ?_
    simp only [MonoidHom.comp_apply, stepSec_gen]
    let i : Fin (d + 1) := (finSuccAboveEquiv c u).1
    have hic : i ≠ c := (finSuccAboveEquiv c u).2
    have hu_eq : u = (finSuccAboveEquiv c).symm ⟨i, hic⟩ := by simp [i]
    by_cases hik : i = k
    · subst hik
      rw [stepProj_stepGen_self, hu_eq, hS.1.retract_gen_of_notMem (by simp), map_one]
    · rw [stepProj_stepGen_of_ne hS hd k i hik]
      have hu_mem : u ∈ ({(finSuccAboveEquiv c).symm ⟨k, hck.symm⟩}ᶜ : Finset (Fin d)) := by
        rw [Finset.mem_compl, Finset.mem_singleton, hu_eq]
        intro hEq
        have hv := congrArg (fun v ↦ (finSuccAboveEquiv c v).1) hEq
        simp only [Equiv.apply_symm_apply] at hv
        exact hik hv
      rw [hS.1.retract_gen_of_mem hu_mem, permOf_gen, hu_eq,
        swapSubEquiv_apply_of_ne c k hck i hic hik]
  exact DFunLike.congr_fun hHom g

private lemma stepExtraRetract_range (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    {k j : Fin (d + 1)} (hkj : k ≠ j) (n : (stepRetract hS hd ({k}ᶜ)).ker) :
    stepExtraRetract hS hd k j hkj n ∈ (stepRetract hS hd ({j}ᶜ)).range ∧
      stepExtraRetract hS hd k j hkj n ∈ (stepRetract hS hd ({k}ᶜ)).ker := by
  let p : OffIdx d := ⟨(k, j), hkj⟩
  let v : (retract ({jIdx p}ᶜ)).ker := (n.1.1 p).left.1 1
  refine ⟨(mem_stepFacet_iff hS hd).mpr ⟨permOf hS (swapSubEquiv k j hkj) v.1, rfl⟩, ?_⟩
  rw [mem_stepFacetKer_iff hS hd]
  change stepProj hS hd k (stepSec hS j (permOf hS (swapSubEquiv k j hkj) v.1)) = 1
  rw [stepProj_stepSec_of_ne hS hd hkj.symm]
  have hmap : ({jIdx p}ᶜ : Finset (Fin d)).map (swapSubEquiv k j hkj).toEmbedding =
      {(finSuccAboveEquiv j).symm ⟨k, hkj⟩}ᶜ :=
    (IsInvolutionRetract.map_compl_singleton (swapSubEquiv k j hkj) (jIdx p)).trans
      (by dsimp only [jIdx, p]; rw [swapSubEquiv_apply_other k j hkj])
  have hv_ker : retract ({jIdx p}ᶜ) v.1 = 1 := v.2
  rw [← hmap, ← hS.1.permHom_retract (permOf_gen hS), hv_ker, map_one, map_one]

private lemma stepExtraRetract_eq_self (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    {k j : Fin (d + 1)} (hkj : k ≠ j) (n : (stepRetract hS hd ({k}ᶜ)).ker)
    (hn_j : n.1 ∈ (stepRetract hS hd ({j}ᶜ)).range) :
    stepExtraRetract hS hd k j hkj n = n.1 := by
  obtain ⟨g, hg⟩ := (mem_stepFacet_iff hS hd).mp hn_j
  have hn_ker : stepProj hS hd k (stepSec hS j g) = 1 := by
    rw [hg]
    exact (mem_stepFacetKer_iff hS hd).mp n.2
  rw [stepProj_stepSec_of_ne hS hd hkj.symm] at hn_ker
  have hret_g : retract ({(finSuccAboveEquiv j).symm ⟨k, hkj⟩}ᶜ) g = 1 :=
    hS.1.permHom_injective (permOf_gen hS) _ (hn_ker.trans (map_one _).symm)
  let p : OffIdx d := ⟨(k, j), hkj⟩
  let g₁ : G := permOf hS (swapSubEquiv j k hkj.symm) g
  have hret_g₁ : retract ({jIdx p}ᶜ) g₁ = 1 := by
    have hmap : ({(finSuccAboveEquiv j).symm ⟨k, hkj⟩}ᶜ : Finset (Fin d)).map
        (swapSubEquiv j k hkj.symm).toEmbedding = {jIdx p}ᶜ :=
      (IsInvolutionRetract.map_compl_singleton (swapSubEquiv j k hkj.symm)
        ((finSuccAboveEquiv j).symm ⟨k, hkj⟩)).trans
        (by rw [swapSubEquiv_apply_other j k hkj.symm]; rfl)
    rw [← hmap]; dsimp only [g₁]
    rw [← hS.1.permHom_retract (permOf_gen hS), hret_g, map_one]
  have hp_val : n.1.1 p = diagHom hS (jIdx p) g₁ := by
    have hsec : (stepSec hS j g).1 p = stepSecCoord hS j p g := rfl
    rw [← hg, hsec]
    simp [stepSecCoord, p, hkj.symm, g₁]
  have hleft1 : ((n.1.1 p).left.1 1).1 = g₁ := by
    rw [hp_val]
    change ((diagFun retract (jIdx p) _).1 1).1 = g₁
    rw [diagFun_val_of_mem retract (Subgroup.one_mem _)]
    simp [hret_g₁]
  change stepSec hS j (permOf hS (swapSubEquiv k j hkj) (((n.1.1 p).left.1 1).1)) = n.1
  rw [hleft1]
  have hinv : permOf hS (swapSubEquiv k j hkj) g₁ = g := by
    have hsymm : swapSubEquiv j k hkj.symm = (swapSubEquiv k j hkj)⁻¹ := by
      rw [Equiv.Perm.inv_def, swapSubEquiv_symm]
    dsimp only [g₁]
    rw [hsymm, hS.1.permHom_apply_symm (permOf_gen hS)]
  rw [hinv, hg]

private lemma stepExtraRetract_mem_facet (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    {k j : Fin (d + 1)} (hkj : k ≠ j) {c : Fin (d + 1)} (hck : c ≠ k)
    (n : (stepRetract hS hd ({k}ᶜ)).ker) (hn_c : n.1 ∈ (stepRetract hS hd ({c}ᶜ)).range) :
    stepExtraRetract hS hd k j hkj n ∈ (stepRetract hS hd ({c}ᶜ)).range := by
  by_cases hcj : c = j
  · subst hcj
    exact (stepExtraRetract_range hS hd hkj n).1
  · obtain ⟨g, hg⟩ := (mem_stepFacet_iff hS hd).mp hn_c
    have hn_ker : stepProj hS hd k (stepSec hS c g) = 1 := by
      rw [hg]
      exact (mem_stepFacetKer_iff hS hd).mp n.2
    rw [stepProj_stepSec_of_ne hS hd hck] at hn_ker
    have hret_g : retract ({(finSuccAboveEquiv c).symm ⟨k, hck.symm⟩}ᶜ) g = 1 :=
      hS.1.permHom_injective (permOf_gen hS) _ (hn_ker.trans (map_one _).symm)
    let p : OffIdx d := ⟨(k, j), hkj⟩
    let m' : Fin d := (finSuccAboveEquiv k).symm ⟨c, hck⟩
    let g₁ : G := permOf hS (swapSubEquiv c k hck) g
    have hmj' : m' ≠ jIdx p := by
      intro hEq
      have hv := congrArg (fun v ↦ (finSuccAboveEquiv k v).1) hEq
      simp only [m', jIdx, p, Equiv.apply_symm_apply] at hv
      exact hcj hv
    have hret_g₁ : retract ({m'}ᶜ) g₁ = 1 := by
      have hmap : ({(finSuccAboveEquiv c).symm ⟨k, hck.symm⟩}ᶜ : Finset (Fin d)).map
          (swapSubEquiv c k hck).toEmbedding = {m'}ᶜ :=
        (IsInvolutionRetract.map_compl_singleton (swapSubEquiv c k hck)
          ((finSuccAboveEquiv c).symm ⟨k, hck.symm⟩)).trans
          (by rw [swapSubEquiv_apply_other c k hck])
      rw [← hmap]; dsimp only [g₁]
      rw [← hS.1.permHom_retract (permOf_gen hS), hret_g, map_one]
    have hp_val : n.1.1 p = offHom hS hmj' g₁ := by
      have hsec : (stepSec hS c g).1 p = stepSecCoord hS c p g := rfl
      rw [← hg, hsec]
      simp [stepSecCoord, p, hck, hcj, g₁]
    let n₁ : (retract ({m'}ᶜ)).ker := ⟨g₁, hret_g₁⟩
    let n₁' : (retract ({m'}ᶜ)).ker :=
      ⟨g₁ * (retract ({m'}ᶜ) g₁)⁻¹, mul_retract_inv_mem_ker hS m' g₁⟩
    have hleft1 : ((n.1.1 p).left.1 1).1 =
        permOf hS (Equiv.swap m' (jIdx p)) (extraOf hS m' (jIdx p) hmj' n₁) := by
      rw [hp_val]
      change (offVal hS hmj' n₁' 1).1 = _
      have h11 : (1 : G) = 1 * 1 := (mul_one 1).symm
      rw [h11, offVal_eq_of_mul hS hmj' n₁' (Subgroup.one_mem _) (Subgroup.one_mem _)]
      have hsub : (⟨(1 : G)⁻¹ * n₁'.1 * 1, conj_inv_mem_ker retract m' n₁'.2 1⟩ :
          (retract ({m'}ᶜ)).ker) = n₁ := by
        ext; simp [n₁, n₁', hret_g₁]
      rw [hsub]; simp
    let x₀ : G := extraOf hS m' (jIdx p) hmj' n₁
    have hx₀_j : x₀ ∈ (retract ({jIdx p}ᶜ)).range := (extraOf_range hS hmj' n₁).1
    have hswap_m : permOf hS (Equiv.swap m' (jIdx p)) x₀ ∈ (retract ({m'}ᶜ)).range := by
      have hmem := (hS.1.permHom_mem_facet_iff (permOf_gen hS) (Equiv.swap m' (jIdx p))
        (g := x₀) (k := jIdx p)).mpr hx₀_j
      rwa [Equiv.swap_apply_right] at hmem
    have hkj_m : swapSubEquiv k j hkj m' = (finSuccAboveEquiv j).symm ⟨c, hcj⟩ :=
      swapSubEquiv_apply_of_ne k j hkj c hck hcj
    have hy_c' : permOf hS (swapSubEquiv k j hkj) (permOf hS (Equiv.swap m' (jIdx p)) x₀) ∈
        (retract ({(finSuccAboveEquiv j).symm ⟨c, hcj⟩}ᶜ)).range := by
      rw [← hkj_m]
      exact (hS.1.permHom_mem_facet_iff (permOf_gen hS) (swapSubEquiv k j hkj)).mpr hswap_m
    change stepSec hS j (permOf hS (swapSubEquiv k j hkj) (((n.1.1 p).left.1 1).1)) ∈ _
    rw [hleft1]
    exact stepSec_mem_stepFacet_of_mem_facet hS hd hcj hy_c'

private lemma stepExtraRetract_conj_eq_one (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    {k j : Fin (d + 1)} (hkj : k ≠ j) {c : Fin (d + 1)} (hck : c ≠ k)
    (n : (stepRetract hS hd ({k}ᶜ)).ker) (g' : StepGroup hS)
    (hconj : g' * n.1 * g'⁻¹ ∈ (stepRetract hS hd ({k}ᶜ)).ker)
    (hn_c : n.1 ∈ (stepRetract hS hd ({c}ᶜ)).range)
    (hg'_k : g' ∈ (stepRetract hS hd ({k}ᶜ)).range)
    (hnot_mul : ¬ ∃ x ∈ (stepRetract hS hd ({k}ᶜ)).range ⊓ (stepRetract hS hd ({j}ᶜ)).range,
      ∃ y ∈ (stepRetract hS hd ({k}ᶜ)).range ⊓ (stepRetract hS hd ({c}ᶜ)).range, x * y = g') :
    stepExtraRetract hS hd k j hkj ⟨g' * n.1 * g'⁻¹, hconj⟩ = 1 := by
  obtain ⟨x, rfl⟩ := (mem_stepFacet_iff hS hd).mp hg'_k
  let p : OffIdx d := ⟨(k, j), hkj⟩
  have hx_p : (stepSec hS k x).1 p = SemidirectProduct.inr x := by
    change stepSecCoord hS k p x = _
    simp [stepSecCoord, p]
  have hn_right : (n.1.1 p).right = 1 := by
    rw [stepRight_eq_stepProj hS hd p n.1]
    exact (mem_stepFacetKer_iff hS hd).mp n.2
  have hconj_left : (((stepSec hS k x * n.1 * (stepSec hS k x)⁻¹).1 p).left.1 1).1 =
      ((n.1.1 p).left.1 x⁻¹).1 := by
    have hp_eq : (stepSec hS k x * n.1 * (stepSec hS k x)⁻¹).1 p =
        SemidirectProduct.inr x * SemidirectProduct.inl (n.1.1 p).left *
          (SemidirectProduct.inr x)⁻¹ := by
      have hn_mk : n.1.1 p = SemidirectProduct.inl (n.1.1 p).left := by
        ext <;> simp [hn_right]
      change (stepSec hS k x).1 p * n.1.1 p * ((stepSec hS k x).1 p)⁻¹ = _
      rw [hx_p, hn_mk]; rfl
    rw [hp_eq, ← map_inv, ← SemidirectProduct.inl_aut, SemidirectProduct.left_inl]
    simp [indAct]
  suffices hzero : ((n.1.1 p).left.1 x⁻¹).1 = 1 by
    change stepSec hS j (permOf hS (swapSubEquiv k j hkj)
      ((((stepSec hS k x * n.1 * (stepSec hS k x)⁻¹).1 p).left.1 1).1)) = 1
    rw [hconj_left, hzero, map_one, map_one]
  by_cases hcj : c = j
  · subst hcj
    obtain ⟨g, hg⟩ := (mem_stepFacet_iff hS hd).mp hn_c
    let g₁ : G := permOf hS (swapSubEquiv c k hck) g
    have hp_val : n.1.1 p = diagHom hS (jIdx p) g₁ := by
      have hsec : (stepSec hS c g).1 p = stepSecCoord hS c p g := rfl
      rw [← hg, hsec]
      simp [stepSecCoord, p, hck, g₁]
    have hx_not : x⁻¹ ∉ (retract ({jIdx p}ᶜ)).range := by
      intro hx_in
      have hx_mem : x ∈ (retract ({jIdx p}ᶜ)).range := inv_inv x ▸ Subgroup.inv_mem _ hx_in
      have hk_mem : stepSec hS k x ∈ (stepRetract hS hd ({k}ᶜ)).range :=
        (mem_stepFacet_iff hS hd).mpr ⟨x, rfl⟩
      have hc_mem : stepSec hS k x ∈ (stepRetract hS hd ({c}ᶜ)).range :=
        stepSec_mem_stepFacet_of_mem_facet hS hd hck hx_mem
      exact hnot_mul ⟨stepSec hS k x, ⟨hk_mem, hc_mem⟩, 1,
        ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩, mul_one _⟩
    rw [hp_val]
    exact diagFun_val_of_notMem retract hx_not
  · obtain ⟨g, hg⟩ := (mem_stepFacet_iff hS hd).mp hn_c
    let m' : Fin d := (finSuccAboveEquiv k).symm ⟨c, hck⟩
    let g₁ : G := permOf hS (swapSubEquiv c k hck) g
    have hmj' : m' ≠ jIdx p := by
      intro hEq
      have hv := congrArg (fun v ↦ (finSuccAboveEquiv k v).1) hEq
      simp only [m', jIdx, p, Equiv.apply_symm_apply] at hv
      exact hcj hv
    have hp_val : n.1.1 p = offHom hS hmj' g₁ := by
      have hsec : (stepSec hS c g).1 p = stepSecCoord hS c p g := rfl
      rw [← hg, hsec]
      simp [stepSecCoord, p, hck, hcj, g₁]
    have hx_not : ¬ ∃ y ∈ (retract ({m'}ᶜ)).range, ∃ p₀ ∈ (retract ({jIdx p}ᶜ)).range,
        y * p₀ = x⁻¹ := by
      rintro ⟨y, hy, p₀, hp₀, hEq⟩
      have hx_eq : x = p₀⁻¹ * y⁻¹ := by
        calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
          _ = (y * p₀)⁻¹ := by rw [hEq]
          _ = p₀⁻¹ * y⁻¹ := by group
      have hk_p : stepSec hS k p₀⁻¹ ∈ (stepRetract hS hd ({k}ᶜ)).range :=
        (mem_stepFacet_iff hS hd).mpr ⟨p₀⁻¹, rfl⟩
      have hj_p : stepSec hS k p₀⁻¹ ∈ (stepRetract hS hd ({j}ᶜ)).range :=
        stepSec_mem_stepFacet_of_mem_facet hS hd hkj.symm (Subgroup.inv_mem _ hp₀)
      have hk_y : stepSec hS k y⁻¹ ∈ (stepRetract hS hd ({k}ᶜ)).range :=
        (mem_stepFacet_iff hS hd).mpr ⟨y⁻¹, rfl⟩
      have hc_y : stepSec hS k y⁻¹ ∈ (stepRetract hS hd ({c}ᶜ)).range :=
        stepSec_mem_stepFacet_of_mem_facet hS hd hck (Subgroup.inv_mem _ hy)
      exact hnot_mul ⟨stepSec hS k p₀⁻¹, ⟨hk_p, hj_p⟩, stepSec hS k y⁻¹, ⟨hk_y, hc_y⟩,
        by rw [← map_mul, ← hx_eq]⟩
    rw [hp_val]
    exact offVal_val_of_not_exists hS hmj' _ hx_not

private lemma stepSec_swapSubEquiv_eq (hS : IsExtraRetractible gen retract)
    {k j : Fin (d + 1)} (hkj : k ≠ j) {w : G}
    (hw : w ∈ (retract ({jIdx ⟨(k, j), hkj⟩}ᶜ)).range) :
    stepSec hS j (permOf hS (swapSubEquiv k j hkj) w) = stepSec hS k w := by
  rw [hS.1.range_retract_eq_closure] at hw
  induction hw using Subgroup.closure_induction with
  | mem _ hz =>
    obtain ⟨u, hu, rfl⟩ := hz
    let i : Fin (d + 1) := (finSuccAboveEquiv k u).1
    have hik : i ≠ k := (finSuccAboveEquiv k u).2
    have hij : i ≠ j := by
      intro hEq
      have hu_ne : u ≠ jIdx ⟨(k, j), hkj⟩ := by simpa using hu
      refine hu_ne ((finSuccAboveEquiv k).injective (Subtype.ext ?_))
      simpa [jIdx, i] using hEq
    have hu_eq : u = (finSuccAboveEquiv k).symm ⟨i, hik⟩ := by simp [i]
    rw [permOf_gen, hu_eq, swapSubEquiv_apply_of_ne k j hkj i hik hij, stepSec_gen, stepSec_gen]
    simp
  | one => simp
  | mul _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | inv _ _ ih => simp [ih]

private lemma stepExtraRetract_conj (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d)
    {k j : Fin (d + 1)} (hkj : k ≠ j) (q' : StepGroup hS)
    (n : (stepRetract hS hd ({k}ᶜ)).ker)
    (hconj : q' * n.1 * q'⁻¹ ∈ (stepRetract hS hd ({k}ᶜ)).ker)
    (hq'_k : q' ∈ (stepRetract hS hd ({k}ᶜ)).range)
    (hq'_j : q' ∈ (stepRetract hS hd ({j}ᶜ)).range) :
    stepExtraRetract hS hd k j hkj ⟨q' * n.1 * q'⁻¹, hconj⟩ =
      q' * stepExtraRetract hS hd k j hkj n * q'⁻¹ := by
  obtain ⟨p₀, rfl⟩ := (mem_stepFacet_iff hS hd).mp hq'_k
  let p : OffIdx d := ⟨(k, j), hkj⟩
  have hp₀_j : p₀ ∈ (retract ({jIdx p}ᶜ)).range := by
    obtain ⟨w, hw⟩ := (mem_stepFacet_iff hS hd).mp hq'_j
    have hproj := congrArg (stepProj hS hd k) hw
    rw [stepProj_stepSec hS hd k p₀, stepProj_stepSec_of_ne hS hd hkj.symm w] at hproj
    rw [← hproj]
    have hr_mem : retract ({(finSuccAboveEquiv j).symm ⟨k, hkj⟩}ᶜ) w ∈
        (retract ({(finSuccAboveEquiv j).symm ⟨k, hkj⟩}ᶜ)).range := ⟨w, rfl⟩
    have hswap_eq : swapSubEquiv j k hkj.symm ((finSuccAboveEquiv j).symm ⟨k, hkj⟩) = jIdx p :=
      swapSubEquiv_apply_other j k hkj.symm
    rw [← hswap_eq]
    exact (hS.1.permHom_mem_facet_iff (permOf_gen hS) (swapSubEquiv j k hkj.symm)).mpr hr_mem
  have hp₀_p : (stepSec hS k p₀).1 p = SemidirectProduct.inr p₀ := by
    change stepSecCoord hS k p p₀ = _
    simp [stepSecCoord, p]
  have hn_right : (n.1.1 p).right = 1 := by
    rw [stepRight_eq_stepProj hS hd p n.1]
    exact (mem_stepFacetKer_iff hS hd).mp n.2
  have hconj_left : (((stepSec hS k p₀ * n.1 * (stepSec hS k p₀)⁻¹).1 p).left.1 1).1 =
      p₀ * ((n.1.1 p).left.1 1).1 * p₀⁻¹ := by
    have hp_eq : (stepSec hS k p₀ * n.1 * (stepSec hS k p₀)⁻¹).1 p =
        SemidirectProduct.inr p₀ * SemidirectProduct.inl (n.1.1 p).left *
          (SemidirectProduct.inr p₀)⁻¹ := by
      have hn_mk : n.1.1 p = SemidirectProduct.inl (n.1.1 p).left := by
        ext <;> simp [hn_right]
      change (stepSec hS k p₀).1 p * n.1.1 p * ((stepSec hS k p₀).1 p)⁻¹ = _
      rw [hp₀_p, hn_mk]; rfl
    rw [hp_eq, ← map_inv, ← SemidirectProduct.inl_aut, SemidirectProduct.left_inl]
    have heq := congrArg Subtype.val ((n.1.1 p).left.2 1 p₀⁻¹ (Subgroup.inv_mem _ hp₀_j))
    simpa [indAct] using heq
  have hsec_eq : stepSec hS j (permOf hS (swapSubEquiv k j hkj) p₀) = stepSec hS k p₀ :=
    stepSec_swapSubEquiv_eq hS hkj hp₀_j
  change stepSec hS j (permOf hS (swapSubEquiv k j hkj)
      ((((stepSec hS k p₀ * n.1 * (stepSec hS k p₀)⁻¹).1 p).left.1 1).1)) =
    stepSec hS k p₀ * stepExtraRetract hS hd k j hkj n * (stepSec hS k p₀)⁻¹
  rw [hconj_left, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hsec_eq]
  rfl

private lemma isExtraRetractible_step (hS : IsExtraRetractible gen retract) (hd : 1 ≤ d) :
    IsExtraRetractible (stepGen hS) (stepRetract hS hd) := by
  refine ⟨⟨fun i ↦ Subtype.ext (rawStepGen_mul_self hS i), ?_, ?_,
      stepRetract_stepGen_of_mem hS hd, stepRetract_stepGen_of_notMem hS hd⟩,
    ⟨stepPermHom hS, fun σ i ↦ Subtype.ext (stepPermAmb_rawStepGen hS σ i)⟩,
    ⟨stepExtraRetract hS hd, stepExtraRetract_range hS hd, stepExtraRetract_mem_facet hS hd,
      stepExtraRetract_eq_self hS hd, stepExtraRetract_conj_eq_one hS hd,
      stepExtraRetract_conj hS hd⟩⟩
  · intro i h
    let j := otherFin hd i
    let p : OffIdx d := ⟨(i, j.1), j.2⟩
    have hp := congrArg (fun g : StepGroup hS ↦ ((g.1 p).left.1 1).1) h
    refine hS.1.gen_ne_one (jIdx p) ?_
    have h1 : (((stepGen hS i).1 p).left.1 1).1 = gen (jIdx p) := by
      have hp_gen : (stepGen hS i).1 p = ⟨baseInd hS (jIdx p), 1⟩ := by
        simp [stepGen, rawStepGen, p]
      rw [hp_gen]
      change ((diagFun retract (jIdx p) ⟨gen (jIdx p), gen_mem_ker hS (jIdx p)⟩).1 1).1 =
        gen (jIdx p)
      rw [diagFun_val_of_mem retract (Subgroup.one_mem _)]
      group
    have h2 : (((1 : StepGroup hS).1 p).left.1 1).1 = 1 := rfl
    exact h1.symm.trans (hp.trans h2)
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Subgroup.closure_induction with
    | mem _ hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Subgroup.subset_closure ⟨i, rfl⟩
    | one => exact Subgroup.one_mem _
    | mul a b ha hb iha ihb => exact Subgroup.mul_mem _ iha ihb
    | inv a ha iha => exact Subgroup.inv_mem _ iha

private lemma finite_stepGroup (hS : IsExtraRetractible gen retract) [Finite G] :
    Finite (StepGroup hS) :=
  @Subtype.finite (StepAmb retract)
    (@Pi.finite (OffIdx d) (fun p ↦ IndExt retract (jIdx p)) inferInstance
      (fun _ ↦ Finite.of_equiv _ SemidirectProduct.equivProd.symm)) _

end Step

/-- For every dimension `d ≥ 1`, there exists a finite group `G : Type u` with coordinate
involutions `gen : Fin d → G` and subset retractions `retract : Finset (Fin d) → G →* G`
satisfying `Subgroup.IsExtraRetractible gen retract`. -/
theorem exists_finite_isExtraRetractible.{u} {d : ℕ} (hd : 1 ≤ d) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G)
      (gen : Fin d → G) (retract : Finset (Fin d) → G →* G),
      IsExtraRetractible gen retract := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  clear hd
  induction m with
  | zero =>
    exact ⟨ULift.{u} (Multiplicative (ZMod 2)), inferInstance, inferInstance, _, _,
      isExtraRetractible_zmod_two_fin_one.{u}⟩
  | succ n ih =>
    obtain ⟨G, hGrp, hFin, gen, retract, hS⟩ := ih
    exact ⟨@StepGroup (n + 1) G hGrp gen retract hS, inferInstance,
      @finite_stepGroup (n + 1) G hGrp gen retract hS hFin,
      @stepGen (n + 1) G hGrp gen retract hS,
      @stepRetract (n + 1) G hGrp gen retract hS (Nat.succ_le_succ (Nat.zero_le n)),
      @isExtraRetractible_step (n + 1) G hGrp gen retract hS
        (Nat.succ_le_succ (Nat.zero_le n))⟩

end Subgroup
