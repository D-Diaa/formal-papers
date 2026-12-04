module

public import PaperLib.AlgebraicGeometry.EquivariantCohomology.FlagSchubert
public import Mathlib.RingTheory.Localization.FractionRing

import PaperLib.GroupTheory.Perm.BruhatCover
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp

/-!
# Equivariant Localization Pushforwards, Kronecker Duality, and `flagToProjPush` Recurrence

Atiyah–Bott torus localization pushforwards and pullbacks along the geometric correspondence
$\mathrm{Fl}(n) \xrightarrow{\varphi} G(m, n) \xleftarrow{\pi} \mathrm{Fl}(1, m; n)
\xrightarrow{\psi} \mathbb{P}^{n - 1}$, equivariant Kronecker duality for $[X_w]_T$ and $[X^u]_T$,
integral equivariant Schubert structure constants $c_{w, v}^u \in R[t_0, \dots, t_{n-1}]$,
projective subspace classes $[L_S]_T$, and divided-difference recurrences for
$\psi_* \pi^* \varphi_*([X_w]_T [X^u]_T)$.

## Main declarations

- **Tangent Euler classes and fixed-point projections**:
  `AlgebraicGeometry.EquivariantFlag.flagEulerClass`,
  `AlgebraicGeometry.EquivariantFlag.grassEulerClass`,
  `AlgebraicGeometry.EquivariantFlag.projEulerClass`,
  `AlgebraicGeometry.EquivariantFlag.grassFixedPt`,
  `AlgebraicGeometry.EquivariantFlag.flagToGrassFiberEuler`,
  `AlgebraicGeometry.EquivariantFlag.partialToProjFiberEuler`,
  `AlgebraicGeometry.EquivariantFlag.flagEulerClass_eq_mul_grassEulerClass`,
  `AlgebraicGeometry.EquivariantFlag.grassEulerClass_mul_projFiber_eq`.
- **Atiyah–Bott pushforward/pullback maps, projection formulas, and Kronecker duality**:
  `AlgebraicGeometry.EquivariantFlag.flagPushPt`,
  `AlgebraicGeometry.EquivariantFlag.grassPushPt`,
  `AlgebraicGeometry.EquivariantFlag.projPushPt`,
  `AlgebraicGeometry.EquivariantFlag.flagToGrassPull`,
  `AlgebraicGeometry.EquivariantFlag.flagToGrassPush`,
  `AlgebraicGeometry.EquivariantFlag.partialToGrassPull`,
  `AlgebraicGeometry.EquivariantFlag.partialToProjPull`,
  `AlgebraicGeometry.EquivariantFlag.partialToProjPush`,
  `AlgebraicGeometry.EquivariantFlag.partialToGrassPush`,
  `AlgebraicGeometry.EquivariantFlag.partialPushPt`,
  `AlgebraicGeometry.EquivariantFlag.flagPushPt_mul_flagToGrassPull`,
  `AlgebraicGeometry.EquivariantFlag.grassPushPt_mul_partialPushPull`,
  `AlgebraicGeometry.EquivariantFlag.flagPushPt_equivSchubertClass_mul_opp`,
  `AlgebraicGeometry.EquivariantFlag.equivSchubertCoeff`,
  `AlgebraicGeometry.EquivariantFlag.equivSchubertClass_mul_eq_sum`,
  `AlgebraicGeometry.EquivariantFlag.algebraMap_equivSchubertCoeff_eq_flagPushPt`.
- **Projective subspace classes and `flagToProjPush` recurrence**:
  `AlgebraicGeometry.EquivariantFlag.projSubspaceClass`,
  `AlgebraicGeometry.EquivariantFlag.projSubspaceClass_sub_rename_swap`,
  `AlgebraicGeometry.EquivariantFlag.flagToProjPush`,
  `AlgebraicGeometry.EquivariantFlag.flagToProjPush_revPerm_mul_opp`,
  `AlgebraicGeometry.EquivariantFlag.flagToProjPush_schubert_mul_opp_step`.
-/

@[expose] public section

namespace AlgebraicGeometry.EquivariantFlag

open TauCeti TauCeti.BraidGroup MvPolynomial PaperLib.GroupTheory.Perm

/-! ### Section 1: Tangent Euler Classes and Factorizations -/

section EulerClasses

variable {R : Type*} [CommRing R] {n : ℕ}

private lemma transposition_apply_transposition (r : Fin (n - 1)) (k : Fin n) :
    transposition r (transposition r k) = k := by
  rw [transposition_eq_swap, Equiv.swap_apply_self]

variable (R) in
/-- Equivariant tangent Euler class at the $T$-fixed point `v` of $\mathrm{Fl}(n)$:
$e_T(T_v \mathrm{Fl}(n)) = \prod_{a < b} (t_{\mathrm{rev}(v(b))} - t_{\mathrm{rev}(v(a))})$. -/
noncomputable def flagEulerClass (v : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) R :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    (X (v p.2).rev - X (v p.1).rev)

/-- Definitional unfolding of `flagEulerClass`. -/
lemma flagEulerClass_def (v : Equiv.Perm (Fin n)) :
    flagEulerClass R v =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (X (v p.2).rev - X (v p.1).rev) := rfl

variable (R) in
/-- Equivariant tangent Euler class at the $T$-fixed point `I` of $G(m, n)$:
$e_T(T_I G(m, n)) = \prod_{k \in I} \prod_{l \notin I} (t_l - t_k)$. -/
noncomputable def grassEulerClass (I : Finset (Fin n)) : MvPolynomial (Fin n) R :=
  ∏ k ∈ I, ∏ l ∈ Iᶜ, (X l - X k)

/-- Definitional unfolding of `grassEulerClass`. -/
lemma grassEulerClass_def (I : Finset (Fin n)) :
    grassEulerClass R I = ∏ k ∈ I, ∏ l ∈ Iᶜ, (X l - X k) := rfl

variable (R) in
/-- Equivariant tangent Euler class at the $T$-fixed point `x` of $\mathbb{P}^{n - 1}$:
$e_T(T_x \mathbb{P}^{n - 1}) = \prod_{l \ne x} (t_l - t_x)$. -/
noncomputable def projEulerClass (x : Fin n) : MvPolynomial (Fin n) R :=
  ∏ l ∈ Finset.univ.erase x, (X l - X x)

/-- Definitional unfolding of `projEulerClass`. -/
lemma projEulerClass_def (x : Fin n) :
    projEulerClass R x = ∏ l ∈ Finset.univ.erase x, (X l - X x) := rfl

/-- The Grassmannian $T$-fixed point image of `v : Equiv.Perm (Fin n)` under
$\varphi : \mathrm{Fl}(n) \to G(m, n)$: `I = {(v a).rev | a < m}`. -/
def grassFixedPt (m : ℕ) (v : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter fun a : Fin n ↦ a.val < m).image fun a ↦ (v a).rev

/-- Definitional unfolding of `grassFixedPt`. -/
lemma grassFixedPt_def (m : ℕ) (v : Equiv.Perm (Fin n)) :
    grassFixedPt m v =
      (Finset.univ.filter fun a : Fin n ↦ a.val < m).image fun a ↦ (v a).rev := rfl

lemma card_grassFixedPt {m : ℕ} (hm : m ≤ n) (v : Equiv.Perm (Fin n)) :
    (grassFixedPt m v).card = m := by
  rw [grassFixedPt_def, Finset.card_image_of_injective _
    (fun a b h ↦ v.injective (Fin.rev_injective h))]
  have hbij : (Finset.univ.filter fun a : Fin n ↦ a.val < m).card =
      (Finset.univ : Finset (Fin m)).card :=
    Finset.card_bij (fun a ha ↦ ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
  simpa using hbij

lemma grassFixedPt_revPerm (m : ℕ) :
    grassFixedPt m (Fin.revPerm : Equiv.Perm (Fin n)) =
      Finset.univ.filter (fun k : Fin n ↦ k.val < m) := by
  ext k
  simp [grassFixedPt_def, Fin.revPerm_apply]

lemma grassFixedPt_transposition_mul (m : ℕ) (r : Fin (n - 1)) (v : Equiv.Perm (Fin n)) :
    grassFixedPt m (transposition r.rev * v) = (grassFixedPt m v).image (transposition r) := by
  ext k
  simp only [grassFixedPt_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.Perm.mul_apply, rev_transposition, Fin.rev_rev]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨(v a).rev, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩

variable (R) in
/-- Relative tangent Euler class of the fiber of $\varphi : \mathrm{Fl}(n) \to G(m, n)$ at `v`. -/
noncomputable def flagToGrassFiberEuler (m : ℕ) (v : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) R :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ ((p.1.val < m ∧ p.2.val < m) ∨ (m ≤ p.1.val ∧ m ≤ p.2.val))),
    (X (v p.2).rev - X (v p.1).rev)

/-- Definitional unfolding of `flagToGrassFiberEuler`. -/
lemma flagToGrassFiberEuler_def (m : ℕ) (v : Equiv.Perm (Fin n)) :
    flagToGrassFiberEuler R m v =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ ((p.1.val < m ∧ p.2.val < m) ∨ (m ≤ p.1.val ∧ m ≤ p.2.val))),
        (X (v p.2).rev - X (v p.1).rev) := rfl

variable (R) in
/-- Relative tangent Euler class of the fiber of $\psi : \mathrm{Fl}(1, m; n) \to \mathbb{P}^{n-1}$
at `(x, I)` ($x \in I$). -/
noncomputable def partialToProjFiberEuler (x : Fin n) (I : Finset (Fin n)) :
    MvPolynomial (Fin n) R :=
  ∏ k ∈ I.erase x, ∏ l ∈ Iᶜ, (X l - X k)

/-- Definitional unfolding of `partialToProjFiberEuler`. -/
lemma partialToProjFiberEuler_def (x : Fin n) (I : Finset (Fin n)) :
    partialToProjFiberEuler R x I = ∏ k ∈ I.erase x, ∏ l ∈ Iᶜ, (X l - X k) := rfl

/-- Over an integral domain `R`, `X l - X k ≠ 0` whenever `k ≠ l`. -/
lemma X_sub_X_ne_zero [IsDomain R] {k l : Fin n} (hkl : k ≠ l) :
    (X l - X k : MvPolynomial (Fin n) R) ≠ 0 := by
  intro h0
  have hev := congrArg (eval fun i : Fin n ↦ if i = l then (1 : R) else 0) h0
  simp [hkl] at hev

lemma flagEulerClass_ne_zero [IsDomain R] (v : Equiv.Perm (Fin n)) :
    flagEulerClass R v ≠ 0 := by
  rw [flagEulerClass_def, Finset.prod_ne_zero_iff]
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  exact X_sub_X_ne_zero (Fin.rev_injective.ne (v.injective.ne hlt.ne))

lemma grassEulerClass_ne_zero [IsDomain R] (I : Finset (Fin n)) :
    grassEulerClass R I ≠ 0 := by
  rw [grassEulerClass_def, Finset.prod_ne_zero_iff]
  intro k hk
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  exact X_sub_X_ne_zero (fun h ↦ (Finset.mem_compl.mp hl) (h ▸ hk))

lemma projEulerClass_ne_zero [IsDomain R] (x : Fin n) :
    projEulerClass R x ≠ 0 := by
  rw [projEulerClass_def, Finset.prod_ne_zero_iff]
  intro l hl
  exact X_sub_X_ne_zero (Finset.ne_of_mem_erase hl).symm

lemma flagToGrassFiberEuler_ne_zero [IsDomain R] (m : ℕ) (v : Equiv.Perm (Fin n)) :
    flagToGrassFiberEuler R m v ≠ 0 := by
  rw [flagToGrassFiberEuler_def, Finset.prod_ne_zero_iff]
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1
  exact X_sub_X_ne_zero (Fin.rev_injective.ne (v.injective.ne hlt.ne))

lemma partialToProjFiberEuler_ne_zero [IsDomain R] (x : Fin n) (I : Finset (Fin n)) :
    partialToProjFiberEuler R x I ≠ 0 := by
  rw [partialToProjFiberEuler_def, Finset.prod_ne_zero_iff]
  intro k hk
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  exact X_sub_X_ne_zero (fun h ↦ (Finset.mem_compl.mp hl) (h ▸ Finset.mem_of_mem_erase hk))

lemma rename_swap_flagEulerClass (r : Fin (n - 1)) (v : Equiv.Perm (Fin n)) :
    rename (transposition r) (flagEulerClass R (transposition r.rev * v)) =
      flagEulerClass R v := by
  rw [flagEulerClass_def, flagEulerClass_def, map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ by
    simp [Equiv.Perm.mul_apply, rev_transposition, transposition_apply_transposition]

lemma rename_swap_flagToGrassFiberEuler (m : ℕ) (r : Fin (n - 1)) (v : Equiv.Perm (Fin n)) :
    rename (transposition r) (flagToGrassFiberEuler R m (transposition r.rev * v)) =
      flagToGrassFiberEuler R m v := by
  rw [flagToGrassFiberEuler_def, flagToGrassFiberEuler_def, map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ by
    simp [Equiv.Perm.mul_apply, rev_transposition, transposition_apply_transposition]

lemma rename_swap_partialToProjFiberEuler (r : Fin (n - 1)) (x : Fin n) (I : Finset (Fin n)) :
    rename (transposition r)
        (partialToProjFiberEuler R (transposition r x) (I.image (transposition r))) =
      partialToProjFiberEuler R x I := by
  rw [partialToProjFiberEuler_def, partialToProjFiberEuler_def, map_prod]
  refine Finset.prod_bij (fun k _ ↦ transposition r k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_erase, Finset.mem_image] at hk
    obtain ⟨hne, ⟨k₀, hk₀, rfl⟩⟩ := hk
    rw [transposition_apply_transposition]
    exact Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg (transposition r) h), hk₀⟩
  · intro _ _ _ _ h; exact (transposition r).injective h
  · intro k hk
    refine ⟨transposition r k, ?_, transposition_apply_transposition r k⟩
    rw [Finset.mem_erase] at hk ⊢
    exact ⟨fun h ↦ hk.1 ((transposition r).injective h), Finset.mem_image_of_mem _ hk.2⟩
  · intro k _
    rw [map_prod]
    refine Finset.prod_bij (fun l _ ↦ transposition r l) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_compl] at hl ⊢
      intro hmem
      exact hl (by
        have := Finset.mem_image_of_mem (transposition r) hmem
        rwa [transposition_apply_transposition] at this)
    · intro _ _ _ _ h; exact (transposition r).injective h
    · intro l hl
      refine ⟨transposition r l, ?_, transposition_apply_transposition r l⟩
      rw [Finset.mem_compl] at hl ⊢
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨l₀, hl₀, heq⟩ := hmem
      have : l = l₀ := (transposition r).injective heq.symm
      exact hl (this ▸ hl₀)
    · intro l _; simp [rename_X]

/-- **Euler class factorization for $\varphi : \mathrm{Fl}(n) \to G(m, n)$**:
$e_T(T_v \mathrm{Fl}(n)) = e_T(T_{\varphi(v)} G(m, n)) \cdot e_T(T_v \varphi^{-1}(\varphi(v)))$. -/
theorem flagEulerClass_eq_mul_grassEulerClass (m : ℕ) (v : Equiv.Perm (Fin n)) :
    flagEulerClass R v = grassEulerClass R (grassFixedPt m v) * flagToGrassFiberEuler R m v := by
  let A : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let B : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val < m ∧ m ≤ p.2.val
  let C : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ ((p.1.val < m ∧ p.2.val < m) ∨ (m ≤ p.1.val ∧ m ≤ p.2.val))
  have hdisj : Disjoint B C := Finset.disjoint_filter.mpr fun p _ hB hC ↦ by omega
  have hunion : B ∪ C = A := by
    ext p
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h, _⟩) <;> omega
    · intro hlt
      by_cases h1 : p.1.val < m
      · by_cases h2 : p.2.val < m
        · exact Or.inr ⟨hlt, Or.inl ⟨h1, h2⟩⟩
        · exact Or.inl ⟨h1, Nat.le_of_not_lt h2⟩
      · exact Or.inr ⟨hlt, Or.inr ⟨Nat.le_of_not_lt h1, by omega⟩⟩
  rw [flagEulerClass_def, flagToGrassFiberEuler_def]
  change (∏ p ∈ A, (X (v p.2).rev - X (v p.1).rev : MvPolynomial (Fin n) R)) =
    grassEulerClass R (grassFixedPt m v) *
      ∏ p ∈ C, (X (v p.2).rev - X (v p.1).rev)
  rw [← hunion, Finset.prod_union hdisj]
  congr 1
  rw [grassEulerClass_def, ← Finset.prod_product']
  refine Finset.prod_bij (fun p _ ↦ ((v p.1).rev, (v p.2).rev)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩, rfl⟩, ?_⟩
    rw [Finset.mem_compl, grassFixedPt_def, Finset.mem_image]
    rintro ⟨a, ha, heq⟩
    have ha_lt : a.val < m := (Finset.mem_filter.mp ha).2
    have hEq : a = p.2 := v.injective (Fin.rev_injective heq)
    omega
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (v.injective (Fin.rev_injective h.1)) (v.injective (Fin.rev_injective h.2))
  · intro ⟨k, l⟩ hkl
    rw [Finset.mem_product, Finset.mem_compl] at hkl
    rw [grassFixedPt_def, Finset.mem_image] at hkl
    obtain ⟨⟨a, ha, rfl⟩, hl⟩ := hkl
    let b : Fin n := v⁻¹ l.rev
    have hb_ge : m ≤ b.val := by
      by_contra hlt; apply hl
      rw [Finset.mem_image]
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩, by simp [b]⟩
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2, hb_ge⟩,
      by simp [b]⟩
  · intro _ _; rfl

/-- **Euler class factorization for $\mathrm{Fl}(1, m; n)$**: for `x ∈ I`,
$e_T(T_I G(m, n)) \cdot \prod_{k \in I \setminus \{x\}} (t_k - t_x) =
e_T(T_x \mathbb{P}^{n - 1}) \cdot e_T(T_{(x, I)} \psi^{-1}(x))$. -/
theorem grassEulerClass_mul_projFiber_eq {x : Fin n} {I : Finset (Fin n)} (hx : x ∈ I) :
    grassEulerClass R I * (∏ k ∈ I.erase x, (X k - X x)) =
      projEulerClass R x * partialToProjFiberEuler R x I := by
  rw [grassEulerClass_def, partialToProjFiberEuler_def, projEulerClass_def,
    ← Finset.mul_prod_erase I _ hx]
  have hdisj : Disjoint (Iᶜ) (I.erase x) :=
    Finset.disjoint_left.mpr fun l hl hmem ↦ (Finset.mem_compl.mp hl) (Finset.mem_of_mem_erase hmem)
  have hunion : Iᶜ ∪ I.erase x = Finset.univ.erase x := by
    ext l
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact fun heq ↦ h (heq ▸ hx)
      · exact hne
    · intro hne
      by_cases hl : l ∈ I
      · exact Or.inr ⟨hne, hl⟩
      · exact Or.inl hl
  rw [← hunion, Finset.prod_union hdisj]; ring

end EulerClasses

/-! ### Section 2: Atiyah–Bott Localization Pushforwards and Kronecker Duality -/

section PushforwardAndDuality

/-- Shorthand for the localized equivariant coefficient ring
`FractionRing (MvPolynomial (Fin n) R)`. -/
abbrev EquivFrac (R : Type*) [CommRing R] (n : ℕ) :=
  FractionRing (MvPolynomial (Fin n) R)

/-- Ring automorphism of `EquivFrac R n` induced by swapping torus parameters `t_r ↔ t_{r+1}`. -/
noncomputable def renameSwapFrac (R : Type*) [CommRing R] {n : ℕ}
    (r : Fin (n - 1)) : EquivFrac R n ≃+* EquivFrac R n :=
  IsLocalization.ringEquivOfRingEquiv (EquivFrac R n) (EquivFrac R n)
    (renameEquiv R (transposition r)).toRingEquiv
    (MulEquivClass.map_nonZeroDivisors (renameEquiv R (transposition r)).toRingEquiv)

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

omit [IsDomain R] in
@[simp]
lemma renameSwapFrac_algebraMap (r : Fin (n - 1)) (p : MvPolynomial (Fin n) R) :
    renameSwapFrac R r (algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n) p) =
      algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n) (rename (transposition r) p) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ _

omit [IsDomain R] in
lemma algebraMap_ne_zero {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) :
    algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n) p ≠ 0 :=
  fun h ↦ hp (IsFractionRing.injective (MvPolynomial (Fin n) R) (EquivFrac R n)
    (by rwa [map_zero]))

variable (R) in
/-- Atiyah–Bott localization pushforward $\mathrm{Fl}(n) \to \mathrm{pt}$ over `EquivFrac R n`. -/
noncomputable def flagPushPt (f : Equiv.Perm (Fin n) → EquivFrac R n) : EquivFrac R n :=
  ∑ v : Equiv.Perm (Fin n), f v / algebraMap _ (EquivFrac R n) (flagEulerClass R v)

lemma flagPushPt_def (f : Equiv.Perm (Fin n) → EquivFrac R n) :
    flagPushPt R f =
      ∑ v : Equiv.Perm (Fin n), f v / algebraMap _ (EquivFrac R n) (flagEulerClass R v) := rfl

variable (R) in
/-- Atiyah–Bott localization pushforward $G(m, n) \to \mathrm{pt}$ over `EquivFrac R n`. -/
noncomputable def grassPushPt (m : ℕ)
    (g : {I : Finset (Fin n) // I.card = m} → EquivFrac R n) : EquivFrac R n :=
  ∑ I : {I : Finset (Fin n) // I.card = m},
    g I / algebraMap _ (EquivFrac R n) (grassEulerClass R I.1)

lemma grassPushPt_def (m : ℕ) (g : {I : Finset (Fin n) // I.card = m} → EquivFrac R n) :
    grassPushPt R m g =
      ∑ I : {I : Finset (Fin n) // I.card = m},
        g I / algebraMap _ (EquivFrac R n) (grassEulerClass R I.1) := rfl

variable (R) in
/-- Atiyah–Bott localization pushforward $\mathbb{P}^{n - 1} \to \mathrm{pt}$ over
`EquivFrac R n`. -/
noncomputable def projPushPt (h : Fin n → EquivFrac R n) : EquivFrac R n :=
  ∑ x : Fin n, h x / algebraMap _ (EquivFrac R n) (projEulerClass R x)

lemma projPushPt_def (h : Fin n → EquivFrac R n) :
    projPushPt R h = ∑ x : Fin n, h x / algebraMap _ (EquivFrac R n) (projEulerClass R x) := rfl

variable (R) in
/-- Pullback $\varphi^* : H^*_T(G(m, n)) \to H^*_T(\mathrm{Fl}(n))$ at localized fixed points. -/
noncomputable def flagToGrassPull {m : ℕ} (hm : m ≤ n)
    (g : {I : Finset (Fin n) // I.card = m} → EquivFrac R n) :
    Equiv.Perm (Fin n) → EquivFrac R n :=
  fun v ↦ g ⟨grassFixedPt m v, card_grassFixedPt hm v⟩

omit [IsDomain R] in
lemma flagToGrassPull_def {m : ℕ} (hm : m ≤ n)
    (g : {I : Finset (Fin n) // I.card = m} → EquivFrac R n) (v : Equiv.Perm (Fin n)) :
    flagToGrassPull R hm g v = g ⟨grassFixedPt m v, card_grassFixedPt hm v⟩ := rfl

variable (R) in
/-- Localization pushforward $\varphi_* : H^*_T(\mathrm{Fl}(n)) \to H^*_T(G(m, n))$. -/
noncomputable def flagToGrassPush (m : ℕ) (f : Equiv.Perm (Fin n) → EquivFrac R n) :
    {I : Finset (Fin n) // I.card = m} → EquivFrac R n :=
  fun I ↦ ∑ v ∈ Finset.univ.filter (fun v : Equiv.Perm (Fin n) ↦ grassFixedPt m v = I.1),
    f v / algebraMap _ (EquivFrac R n) (flagToGrassFiberEuler R m v)

lemma flagToGrassPush_def (m : ℕ) (f : Equiv.Perm (Fin n) → EquivFrac R n)
    (I : {I : Finset (Fin n) // I.card = m}) :
    flagToGrassPush R m f I =
      ∑ v ∈ Finset.univ.filter (fun v : Equiv.Perm (Fin n) ↦ grassFixedPt m v = I.1),
        f v / algebraMap _ (EquivFrac R n) (flagToGrassFiberEuler R m v) := rfl

variable (R) in
/-- Pullback $\pi^* : H^*_T(G(m, n)) \to H^*_T(\mathrm{Fl}(1, m; n))$ on pairs `(x, I)` with
`x ∈ I`. -/
noncomputable def partialToGrassPull (m : ℕ)
    (g : {I : Finset (Fin n) // I.card = m} → EquivFrac R n) :
    {p : Fin n × {I : Finset (Fin n) // I.card = m} // p.1 ∈ p.2.1} → EquivFrac R n :=
  fun p ↦ g p.1.2

omit [IsDomain R] in
lemma partialToGrassPull_def (m : ℕ)
    (g : {I : Finset (Fin n) // I.card = m} → EquivFrac R n)
    (p : {p : Fin n × {I : Finset (Fin n) // I.card = m} // p.1 ∈ p.2.1}) :
    partialToGrassPull R m g p = g p.1.2 := rfl

variable (R) in
/-- Pullback $\psi^* : H^*_T(\mathbb{P}^{n - 1}) \to H^*_T(\mathrm{Fl}(1, m; n))$. -/
noncomputable def partialToProjPull (m : ℕ) (h : Fin n → EquivFrac R n) :
    {p : Fin n × {I : Finset (Fin n) // I.card = m} // p.1 ∈ p.2.1} → EquivFrac R n :=
  fun p ↦ h p.1.1

omit [IsDomain R] in
lemma partialToProjPull_def (m : ℕ) (h : Fin n → EquivFrac R n)
    (p : {p : Fin n × {I : Finset (Fin n) // I.card = m} // p.1 ∈ p.2.1}) :
    partialToProjPull R m h p = h p.1.1 := rfl

variable (R) in
/-- Localization pushforward $\psi_* : H^*_T(\mathrm{Fl}(1, m; n)) \to H^*_T(\mathbb{P}^{n-1})$. -/
noncomputable def partialToProjPush (m : ℕ)
    (F : {p : Fin n × {I : Finset (Fin n) // I.card = m} // p.1 ∈ p.2.1} → EquivFrac R n) :
    Fin n → EquivFrac R n :=
  fun x ↦ ∑ I : {I : Finset (Fin n) // I.card = m},
    if hx : x ∈ I.1 then
      F ⟨(x, I), hx⟩ / algebraMap _ (EquivFrac R n) (partialToProjFiberEuler R x I.1)
    else 0

lemma partialToProjPush_def (m : ℕ)
    (F : {p : Fin n × {I : Finset (Fin n) // I.card = m} // p.1 ∈ p.2.1} → EquivFrac R n)
    (x : Fin n) :
    partialToProjPush R m F x = ∑ I : {I : Finset (Fin n) // I.card = m},
      if hx : x ∈ I.1 then
        F ⟨(x, I), hx⟩ / algebraMap _ (EquivFrac R n) (partialToProjFiberEuler R x I.1)
      else 0 := rfl

variable (R) in
/-- Localization pushforward $\pi_* : H^*_T(\mathrm{Fl}(1, m; n)) \to H^*_T(G(m, n))$. -/
noncomputable def partialToGrassPush (m : ℕ)
    (F : {p : Fin n × {I : Finset (Fin n) // I.card = m} // p.1 ∈ p.2.1} → EquivFrac R n) :
    {I : Finset (Fin n) // I.card = m} → EquivFrac R n :=
  fun I ↦ ∑ x : Fin n,
    if hx : x ∈ I.1 then
      F ⟨(x, I), hx⟩ /
        algebraMap _ (EquivFrac R n) (∏ k ∈ I.1.erase x, (X k - X x : MvPolynomial (Fin n) R))
    else 0

lemma partialToGrassPush_def (m : ℕ)
    (F : {p : Fin n × {I : Finset (Fin n) // I.card = m} // p.1 ∈ p.2.1} → EquivFrac R n)
    (I : {I : Finset (Fin n) // I.card = m}) :
    partialToGrassPush R m F I = ∑ x : Fin n,
      if hx : x ∈ I.1 then
        F ⟨(x, I), hx⟩ /
          algebraMap _ (EquivFrac R n) (∏ k ∈ I.1.erase x, (X k - X x : MvPolynomial (Fin n) R))
      else 0 := rfl

variable (R) in
/-- Atiyah–Bott localization pushforward $\mathrm{Fl}(1, m; n) \to \mathrm{pt}$. -/
noncomputable def partialPushPt (m : ℕ)
    (F : {p : Fin n × {I : Finset (Fin n) // I.card = m} // p.1 ∈ p.2.1} → EquivFrac R n) :
    EquivFrac R n :=
  ∑ x : Fin n, ∑ I : {I : Finset (Fin n) // I.card = m},
    if hx : x ∈ I.1 then
      F ⟨(x, I), hx⟩ /
        algebraMap _ (EquivFrac R n) (projEulerClass R x * partialToProjFiberEuler R x I.1)
    else 0

/-- **Projection formula for $\varphi : \mathrm{Fl}(n) \to G(m, n)$**:
$\int_{\mathrm{Fl}(n)} f \cdot \varphi^*(g) = \int_{G(m, n)} \varphi_*(f) \cdot g$. -/
theorem flagPushPt_mul_flagToGrassPull {m : ℕ} (hm : m ≤ n)
    (f : Equiv.Perm (Fin n) → EquivFrac R n)
    (g : {I : Finset (Fin n) // I.card = m} → EquivFrac R n) :
    flagPushPt R (fun v ↦ f v * flagToGrassPull R hm g v) =
      grassPushPt R m (fun I ↦ flagToGrassPush R m f I * g I) := by
  rw [flagPushPt_def, grassPushPt_def]
  have hpart := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset {I : Finset (Fin n) // I.card = m}))
    (g := fun v : Equiv.Perm (Fin n) ↦ (⟨grassFixedPt m v, card_grassFixedPt hm v⟩ :
      {I : Finset (Fin n) // I.card = m}))
    (fun _ _ ↦ Finset.mem_univ _)
    (f := fun v ↦ f v * flagToGrassPull R hm g v /
      algebraMap _ (EquivFrac R n) (flagEulerClass R v))).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [flagToGrassPush_def, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  have hfilt : (Finset.univ.filter fun v : Equiv.Perm (Fin n) ↦
      (⟨grassFixedPt m v, card_grassFixedPt hm v⟩ : {I : Finset (Fin n) // I.card = m}) = I) =
      Finset.univ.filter fun v : Equiv.Perm (Fin n) ↦ grassFixedPt m v = I.1 :=
    Finset.filter_congr fun v _ ↦ Subtype.ext_iff
  rw [hfilt]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hI : grassFixedPt m v = I.1 := (Finset.mem_filter.mp hv).2
  have hSub : (⟨grassFixedPt m v, card_grassFixedPt hm v⟩ :
      {I : Finset (Fin n) // I.card = m}) = I := Subtype.ext hI
  rw [flagToGrassPull_def, hSub, flagEulerClass_eq_mul_grassEulerClass m v, hI, map_mul]
  ring

/-- **Projection formula along $G(m, n) \xleftarrow{\pi} \mathrm{Fl}(1, m; n) \xrightarrow{\psi}
\mathbb{P}^{n - 1}$**: $\int_{G(m, n)} h \cdot \pi_* \psi^* \alpha =
\int_{\mathrm{Fl}(1, m; n)} \pi^* h \cdot \psi^* \alpha =
\int_{\mathbb{P}^{n - 1}} (\psi_* \pi^* h) \cdot \alpha$. -/
theorem grassPushPt_mul_partialPushPull (m : ℕ)
    (h : {I : Finset (Fin n) // I.card = m} → EquivFrac R n)
    (α : Fin n → EquivFrac R n) :
    grassPushPt R m (fun I ↦ h I * partialToGrassPush R m (partialToProjPull R m α) I) =
      partialPushPt R m (fun p ↦ partialToGrassPull R m h p * partialToProjPull R m α p) ∧
    partialPushPt R m (fun p ↦ partialToGrassPull R m h p * partialToProjPull R m α p) =
      projPushPt R (fun x ↦ partialToProjPush R m (partialToGrassPull R m h) x * α x) := by
  constructor
  · rw [grassPushPt_def, partialPushPt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp only [partialToGrassPush, partialToGrassPull, partialToProjPull, Finset.mul_sum,
      div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [← grassEulerClass_mul_projFiber_eq hx, map_mul]; ring
    · simp
  · rw [partialPushPt, projPushPt_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [partialToProjPush, partialToGrassPull, partialToProjPull, div_eq_mul_inv,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    split_ifs with hx
    · rw [map_mul]; ring
    · simp

/-- `flagPushPt` is equivariant under swapping torus parameters `t_r ↔ t_{r+1}` and
left-multiplying fixed points by `s_{r'}`. -/
private lemma renameSwapFrac_flagPushPt (r : Fin (n - 1))
    (f : Equiv.Perm (Fin n) → EquivFrac R n) :
    renameSwapFrac R r (flagPushPt R f) =
      flagPushPt R (fun v ↦ renameSwapFrac R r (f (transposition r.rev * v))) := by
  rw [flagPushPt_def, flagPushPt_def, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (transposition r.rev)) _ _ fun v ↦ ?_
  rw [map_div₀, renameSwapFrac_algebraMap, Equiv.coe_mulLeft]
  have heul : rename (transposition r) (flagEulerClass R v) =
      flagEulerClass R (transposition r.rev * v) := by
    simpa [← mul_assoc, transposition_mul_self] using
      rename_swap_flagEulerClass (R := R) r (transposition r.rev * v)
  dsimp only
  congr 1
  · congr 1; simp [← mul_assoc, transposition_mul_self]
  · rw [heul]

/-- **Equivariant Kronecker duality**:
$\int_{\mathrm{Fl}(n)} [X_w]_T [X^u]_T = \delta_{w, u}$ in `EquivFrac R n`. -/
theorem flagPushPt_equivSchubertClass_mul_opp (w u : Equiv.Perm (Fin n)) :
    flagPushPt R (fun v ↦
        algebraMap _ (EquivFrac R n) (equivSchubertClass R w v * equivOppSchubertClass R u v)) =
      if w = u then 1 else 0 := by
  have hw0 := Equiv.Perm.isLongest_revPerm n
  suffices ∀ d : ℕ, ∀ w u : Equiv.Perm (Fin n),
      (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) -
        (permCoxeterSystem n).length w = d →
      flagPushPt R (fun v ↦
          algebraMap _ (EquivFrac R n) (equivSchubertClass R w v * equivOppSchubertClass R u v)) =
        if w = u then 1 else 0 from
    this _ w u rfl
  intro d
  induction d with
  | zero =>
    intro w u hd
    have hw : w = Fin.revPerm := eq_revPerm_of_length_eq (by have := hw0.length_le w; omega)
    subst hw
    rw [flagPushPt_def]
    have hterm : ∀ v : Equiv.Perm (Fin n),
        algebraMap _ (EquivFrac R n)
            (equivSchubertClass R Fin.revPerm v * equivOppSchubertClass R u v) /
          algebraMap _ (EquivFrac R n) (flagEulerClass R v) =
          if v = Fin.revPerm then
            algebraMap _ (EquivFrac R n) (equivOppSchubertClass R u Fin.revPerm)
          else 0 := fun v ↦ by
      rw [equivSchubertClass_revPerm]
      split_ifs with hv
      · subst hv
        have heul : flagEulerClass R (Fin.revPerm : Equiv.Perm (Fin n)) =
            ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (X p.2 - X p.1) := by
          rw [flagEulerClass_def]
          exact Finset.prod_congr rfl fun p _ ↦ by simp
        rw [← heul, map_mul, mul_div_cancel_left₀ _
          (algebraMap_ne_zero (flagEulerClass_ne_zero (R := R) Fin.revPerm))]
      · rw [zero_mul, map_zero, zero_div]
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), equivOppSchubertClass_def, hw0.mul_self]
    by_cases hu : Fin.revPerm = u
    · subst hu
      rw [ite_eq_left rfl, hw0.mul_self, equivSchubertClass_one, map_one, map_one]
    · rw [ite_eq_right hu]
      have hne1 : (Fin.revPerm : Equiv.Perm (Fin n)) * u ≠ 1 := fun h1 ↦ hu <| by
        have := congrArg ((Fin.revPerm : Equiv.Perm (Fin n)) * ·) h1
        simpa [← mul_assoc, hw0.mul_self] using this.symm
      have hnot : ¬ (permCoxeterSystem n).BruhatLE (Fin.revPerm * u) 1 := fun hle ↦
        hne1 ((permCoxeterSystem n).bruhatLE_one_iff.mp hle)
      rw [equivSchubertClass_eq_zero_of_not_bruhatLE hnot, map_zero, map_zero]
  | succ d ih =>
    intro w u hd
    have hw_ne : w ≠ Fin.revPerm := fun heq ↦ by subst heq; omega
    obtain ⟨r, hlen_w'⟩ := exists_leftAscent_of_ne_revPerm hw_ne
    set w' := transposition r.rev * w
    have hd' : (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) -
        (permCoxeterSystem n).length w' = d := by omega
    have hlt : (permCoxeterSystem n).length (transposition r.rev * w') <
        (permCoxeterSystem n).length w' := by
      have hcancel : transposition r.rev * w' = w := by
        simp [w', ← mul_assoc, transposition_mul_self]
      rw [hcancel]; omega
    let α : EquivFrac R n :=
      algebraMap _ (EquivFrac R n) (X (strandSucc r) - X (strand r) : MvPolynomial (Fin n) R)
    have hα : α ≠ 0 := algebraMap_ne_zero (X_sub_X_ne_zero (strand_ne_strandSucc r))
    have hpoint : ∀ v : Equiv.Perm (Fin n),
        α * algebraMap _ (EquivFrac R n) (equivSchubertClass R w v * equivOppSchubertClass R u v) =
          (algebraMap _ (EquivFrac R n) (equivSchubertClass R w' v * equivOppSchubertClass R u v) -
            renameSwapFrac R r (algebraMap _ (EquivFrac R n)
              (equivSchubertClass R w' (transposition r.rev * v) *
                equivOppSchubertClass R u (transposition r.rev * v)))) +
          (if (permCoxeterSystem n).length u <
              (permCoxeterSystem n).length (transposition r.rev * u)
           then α * renameSwapFrac R r (algebraMap _ (EquivFrac R n)
              (equivSchubertClass R w' (transposition r.rev * v) *
                equivOppSchubertClass R (transposition r.rev * u) (transposition r.rev * v)))
           else 0) := fun v ↦ by
      have hw_step := equivSchubertClass_sub_rename_swap (R := R) w' v r
      rw [ite_eq_left hlt] at hw_step
      simp only [w', ← mul_assoc, transposition_mul_self, one_mul] at hw_step
      have hu_step := equivOppSchubertClass_sub_rename_swap (R := R) u (transposition r.rev * v) r
      simp only [← mul_assoc, transposition_mul_self, one_mul] at hu_step
      have hu_step' := congrArg (rename (transposition r)) hu_step
      have hren_self : ∀ p : MvPolynomial (Fin n) R,
          rename (transposition r) (rename (transposition r) p) = p := fun p ↦ by
        rw [rename_rename, show (transposition r ∘ transposition r : Fin n → Fin n) = id from
          funext (transposition_apply_transposition r), rename_id_apply]
      rw [map_sub, hren_self] at hu_step'
      have hpoly : (X (strandSucc r) - X (strand r)) *
          (equivSchubertClass R w v * equivOppSchubertClass R u v) =
          (equivSchubertClass R w' v * equivOppSchubertClass R u v -
            rename (transposition r)
              (equivSchubertClass R w' (transposition r.rev * v) *
                equivOppSchubertClass R u (transposition r.rev * v))) +
          if (permCoxeterSystem n).length u <
              (permCoxeterSystem n).length (transposition r.rev * u)
          then (X (strandSucc r) - X (strand r)) *
            rename (transposition r)
              (equivSchubertClass R w' (transposition r.rev * v) *
                equivOppSchubertClass R (transposition r.rev * u) (transposition r.rev * v))
          else 0 := by
        split_ifs at hu_step' ⊢
        · have hsub_ren : rename (transposition r) (X (strand r) - X (strandSucc r) :
              MvPolynomial (Fin n) R) = X (strandSucc r) - X (strand r) := by
            rw [map_sub, rename_X, rename_X, transposition_eq_swap,
              Equiv.swap_apply_left, Equiv.swap_apply_right]
          rw [map_mul, hsub_ren] at hu_step'
          rw [map_mul, map_mul]
          linear_combination
            equivOppSchubertClass R u v * hw_step.symm +
            rename (transposition r) (equivSchubertClass R w' (transposition r.rev * v)) * hu_step'
        · rw [map_zero] at hu_step'
          rw [map_mul, add_zero]
          linear_combination
            equivOppSchubertClass R u v * hw_step.symm +
            rename (transposition r) (equivSchubertClass R w' (transposition r.rev * v)) * hu_step'
      have hmap := congrArg (algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)) hpoly
      split_ifs at hmap ⊢
      · simp only [map_add, map_sub, map_mul, ← renameSwapFrac_algebraMap] at hmap ⊢
        simpa only [α, map_sub] using hmap
      · simp only [add_zero, map_sub, map_mul, ← renameSwapFrac_algebraMap] at hmap ⊢
        simpa only [α, map_sub] using hmap
    have hsum : α * flagPushPt R (fun v ↦
        algebraMap _ (EquivFrac R n) (equivSchubertClass R w v * equivOppSchubertClass R u v)) =
        (flagPushPt R (fun v ↦ algebraMap _ (EquivFrac R n)
          (equivSchubertClass R w' v * equivOppSchubertClass R u v)) -
          renameSwapFrac R r (flagPushPt R (fun v ↦ algebraMap _ (EquivFrac R n)
            (equivSchubertClass R w' v * equivOppSchubertClass R u v)))) +
        (if (permCoxeterSystem n).length u <
            (permCoxeterSystem n).length (transposition r.rev * u)
         then α * renameSwapFrac R r (flagPushPt R (fun v ↦ algebraMap _ (EquivFrac R n)
            (equivSchubertClass R w' v * equivOppSchubertClass R (transposition r.rev * u) v)))
         else 0) := by
      rw [renameSwapFrac_flagPushPt, renameSwapFrac_flagPushPt, flagPushPt_def, flagPushPt_def,
        flagPushPt_def, flagPushPt_def, Finset.mul_sum]
      split_ifs with hlu
      · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hp := hpoint v
        rw [ite_eq_left hlu] at hp
        rw [← mul_div_assoc, hp, add_div, sub_div, mul_div_assoc]
      · rw [add_zero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hp := hpoint v
        rw [ite_eq_right hlu, add_zero] at hp
        rw [← mul_div_assoc, hp, sub_div]
    rw [ih w' u hd'] at hsum
    have hfix : (if w' = u then (1 : EquivFrac R n) else 0) -
        renameSwapFrac R r (if w' = u then 1 else 0) = 0 := by
      split_ifs <;> simp
    rw [hfix, zero_add] at hsum
    split_ifs at hsum with hlu
    · rw [ih w' (transposition r.rev * u) hd'] at hsum
      have heq : (w' = transposition r.rev * u) ↔ (w = u) := by
        constructor
        · intro h; exact mul_left_cancel h
        · intro h; simp [w', h]
      have hres : renameSwapFrac R r
          (if w' = transposition r.rev * u then (1 : EquivFrac R n) else 0) =
          if w = u then 1 else 0 := by
        by_cases hwu : w = u
        · rw [ite_eq_left (heq.mpr hwu), ite_eq_left hwu, map_one]
        · rw [ite_eq_right (fun h ↦ hwu (heq.mp h)), ite_eq_right hwu, map_zero]
      rw [hres] at hsum
      exact mul_left_cancel₀ hα hsum
    · have hne : w ≠ u := fun h ↦ by
        subst h
        exact hlu (by simpa [w'] using Nat.lt_succ_of_le (le_of_eq hlen_w'.symm))
      rw [ite_eq_right hne]
      exact (mul_eq_zero.mp hsum).resolve_left hα

end PushforwardAndDuality

/-! ### Section 3: Integral Equivariant Schubert Structure Constants -/

section StructureConstants

variable {n : ℕ}

/-- In `MvPolynomial (Fin n) ℤ`, distinct linear forms `X a - X b` (`a < b`) are pairwise
relatively prime (via irreducibility in the UFD `MvPolynomial (Fin n) ℤ`). -/
private lemma prime_X_sub_X_int {a b : Fin n} (hab : a ≠ b) :
    Prime (X a - X b : MvPolynomial (Fin n) ℤ) := by
  classical
  let e : Option {x : Fin n // x ≠ a} ≃ Fin n := Equiv.optionSubtypeNe a
  let Φ : MvPolynomial (Fin n) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial {x : Fin n // x ≠ a} ℤ) :=
    (renameEquiv ℤ e.symm).trans (optionEquivLeft ℤ {x : Fin n // x ≠ a})
  have hΦ : Φ (X a - X b) = Polynomial.X - Polynomial.C (X ⟨b, hab.symm⟩) := by
    simp [Φ, map_sub, show e.symm a = none from e.symm_apply_eq.mpr rfl,
      show e.symm b = some ⟨b, hab.symm⟩ from e.symm_apply_eq.mpr rfl]
  have hirr : Irreducible (Φ (X a - X b)) := hΦ ▸ Polynomial.irreducible_X_sub_C _
  have hirr' : Irreducible (X a - X b : MvPolynomial (Fin n) ℤ) :=
    (MulEquiv.irreducible_iff Φ.toMulEquiv).mp hirr
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr'

private lemma isRelPrime_X_sub_X_int {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (hne : (a, b) ≠ (c, d)) :
    IsRelPrime (X b - X a : MvPolynomial (Fin n) ℤ) (X d - X c) := by
  have hp : Prime (X b - X a : MvPolynomial (Fin n) ℤ) := prime_X_sub_X_int hab.ne'
  refine fun u ⟨q, hq⟩ hu2 ↦ ?_
  rcases hp.irreducible.isUnit_or_isUnit hq with hu | hq_unit
  · exact hu
  · exfalso
    have hdvd : (X b - X a : MvPolynomial (Fin n) ℤ) ∣ X d - X c := by
      obtain ⟨r, hr⟩ := hq_unit.exists_left_inv
      refine dvd_trans ⟨r, ?_⟩ hu2
      calc
        u = (r * q) * u := by rw [hr, one_mul]
        _ = (u * q) * r := by ring
        _ = (X b - X a) * r := by rw [← hq]
    obtain ⟨k, hk⟩ := hdvd
    by_cases hc : c ≠ a ∧ c ≠ b
    · have hev := congrArg (eval fun i : Fin n ↦ if i = c then (1 : ℤ) else 0) hk
      simp [hc.1.symm, hc.2.symm, hcd.ne'] at hev
    · by_cases hd : d ≠ a ∧ d ≠ b
      · have hev := congrArg (eval fun i : Fin n ↦ if i = d then (1 : ℤ) else 0) hk
        simp [hd.1.symm, hd.2.symm, hcd.ne] at hev
      · simp only [not_and_or, not_not] at hc hd
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact absurd rfl hcd.ne
        · exact hne rfl
        · omega
        · exact absurd rfl hcd.ne

/-- Any polynomial evaluation `v ↦ evalAtPerm ℤ v P` lies in the `MvPolynomial (Fin n) ℤ`-span of
`{equivSchubertClass ℤ u | u : Equiv.Perm (Fin n)}`. -/
lemma exists_coords_evalAtPerm_int (P : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℤ)) :
    ∃ c : Equiv.Perm (Fin n) → MvPolynomial (Fin n) ℤ,
      ∀ v : Equiv.Perm (Fin n),
        evalAtPerm ℤ v P = ∑ u : Equiv.Perm (Fin n), c u * equivSchubertClass ℤ u v := by
  classical
  suffices ∀ k : ℕ, ∃ c : Equiv.Perm (Fin n) → MvPolynomial (Fin n) ℤ,
      ∀ v : Equiv.Perm (Fin n), (permCoxeterSystem n).length v < k →
        evalAtPerm ℤ v P = ∑ u : Equiv.Perm (Fin n), c u * equivSchubertClass ℤ u v by
    obtain ⟨c, hc⟩ := this ((permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    exact ⟨c, fun v ↦ hc v (Nat.lt_succ_of_le ((Equiv.Perm.isLongest_revPerm n).length_le v))⟩
  intro k
  induction k with
  | zero => exact ⟨0, fun _ hv ↦ absurd hv (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    let Q : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℤ) :=
      P - ∑ u : Equiv.Perm (Fin n), C (c u) * doubleSchubertPoly ℤ u
    have hQ_eval : ∀ v : Equiv.Perm (Fin n),
        evalAtPerm ℤ v Q = evalAtPerm ℤ v P -
          ∑ u : Equiv.Perm (Fin n), c u * equivSchubertClass ℤ u v := fun v ↦ by
      simp [Q, map_sub, map_sum, map_mul, equivSchubertClass_def]
    have hQ_zero : ∀ v : Equiv.Perm (Fin n), (permCoxeterSystem n).length v < k →
        evalAtPerm ℤ v Q = 0 := fun v hv ↦ by
      rw [hQ_eval, hc v hv, sub_self]
    have hdvd : ∀ w : Equiv.Perm (Fin n), (permCoxeterSystem n).length w = k →
        equivSchubertClass ℤ w w ∣ evalAtPerm ℤ w Q := fun w hw ↦ by
      rw [equivSchubertClass_self]
      refine Finset.prod_dvd_of_isRelPrime ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ hne
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hlt1 : (w p₁.1).rev < (w p₁.2).rev := Fin.rev_lt_rev.mpr hp₁.2
        have hlt2 : (w p₂.1).rev < (w p₂.2).rev := Fin.rev_lt_rev.mpr hp₂.2
        refine isRelPrime_X_sub_X_int hlt1 hlt2 fun heq ↦ hne ?_
        rw [Prod.mk.injEq] at heq
        exact Prod.ext (w.injective (Fin.rev_injective heq.1))
          (w.injective (Fin.rev_injective heq.2))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hlt_len : (permCoxeterSystem n).length (w * Equiv.swap p.1 p.2) < k := by
          rw [← hw]
          exact permCoxeterSystem_length_mul_swap_lt_of_gt w hp.1 hp.2
        have h0 := hQ_zero (w * Equiv.swap p.1 p.2) hlt_len
        have hgkm := evalAtPerm_sub_mul_swap_dvd (R := ℤ) w p.1 p.2 Q
        rwa [h0, sub_zero] at hgkm
    let δ : Equiv.Perm (Fin n) → MvPolynomial (Fin n) ℤ := fun w ↦
      if hw : (permCoxeterSystem n).length w = k then (hdvd w hw).choose else 0
    refine ⟨fun u ↦ c u + δ u, fun v hv ↦ ?_⟩
    have hsplit : (∑ u : Equiv.Perm (Fin n), (c u + δ u) * equivSchubertClass ℤ u v) =
        (∑ u : Equiv.Perm (Fin n), c u * equivSchubertClass ℤ u v) +
          ∑ u : Equiv.Perm (Fin n), δ u * equivSchubertClass ℤ u v := by
      simp_rw [add_mul]; rw [Finset.sum_add_distrib]
    rw [hsplit]
    by_cases hvk : (permCoxeterSystem n).length v < k
    · have hδ0 : ∑ u : Equiv.Perm (Fin n), δ u * equivSchubertClass ℤ u v = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          by_cases hu : (permCoxeterSystem n).length u = k
          · have hnot : ¬ (permCoxeterSystem n).BruhatLE u v := fun hle ↦ by
              have := hle.length_le; omega
            rw [equivSchubertClass_eq_zero_of_not_bruhatLE hnot, mul_zero]
          · simp [δ, hu]
      rw [hδ0, add_zero, hc v hvk]
    · have hvk_eq : (permCoxeterSystem n).length v = k := by omega
      have hterm : ∀ u : Equiv.Perm (Fin n),
          δ u * equivSchubertClass ℤ u v =
            if u = v then δ v * equivSchubertClass ℤ v v else 0 := fun u ↦ by
        split_ifs with huv
        · subst huv; rfl
        · by_cases hu : (permCoxeterSystem n).length u = k
          · have hnot : ¬ (permCoxeterSystem n).BruhatLE u v := fun hle ↦ by
              have := hle.length_lt_of_ne huv; omega
            rw [equivSchubertClass_eq_zero_of_not_bruhatLE hnot, mul_zero]
          · simp [δ, hu]
      rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ v)]
      have hδv : δ v * equivSchubertClass ℤ v v = evalAtPerm ℤ v Q := by
        have hδeq : δ v = (hdvd v hvk_eq).choose := dite_eq_left hvk_eq
        rw [hδeq, mul_comm]
        exact (hdvd v hvk_eq).choose_spec.symm
      rw [hδv, hQ_eval]; ring

/-- Integral equivariant Schubert structure constants
$c_{w, v}^u \in \mathbb{Z}[t_0, \dots, t_{n-1}]$
satisfying $[X_w]_T [X_v]_T = \sum_u c_{w, v}^u [X_u]_T$. -/
noncomputable def equivSchubertCoeffInt (w v u : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) ℤ :=
  (exists_coords_evalAtPerm_int (doubleSchubertPoly ℤ w * doubleSchubertPoly ℤ v)).choose u

private lemma equivSchubertClass_mul_eq_sum_int (w v z : Equiv.Perm (Fin n)) :
    equivSchubertClass ℤ w z * equivSchubertClass ℤ v z =
      ∑ u : Equiv.Perm (Fin n), equivSchubertCoeffInt w v u * equivSchubertClass ℤ u z := by
  have h := (exists_coords_evalAtPerm_int
    (doubleSchubertPoly ℤ w * doubleSchubertPoly ℤ v)).choose_spec z
  simpa only [equivSchubertClass_def, map_mul, equivSchubertCoeffInt] using h

variable (R : Type*) [CommRing R] in
/-- **Equivariant Schubert structure constants** $c_{w, v}^u \in R[t_0, \dots, t_{n-1}]$ over an
arbitrary commutative ring `R`, defined by base change from `ℤ`. -/
noncomputable def equivSchubertCoeff (w v u : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) R :=
  MvPolynomial.map (Int.castRingHom R) (equivSchubertCoeffInt w v u)

/-- Definitional unfolding of `equivSchubertCoeff`. -/
lemma equivSchubertCoeff_def {R : Type*} [CommRing R] (w v u : Equiv.Perm (Fin n)) :
    equivSchubertCoeff R w v u =
      MvPolynomial.map (Int.castRingHom R) (equivSchubertCoeffInt w v u) := rfl

/-- **Equivariant Schubert product expansion** over an arbitrary commutative ring `R`:
$[X_w]_T(z) [X_v]_T(z) = \sum_{u \in S_n} c_{w, v}^u [X_u]_T(z)$. -/
theorem equivSchubertClass_mul_eq_sum {R : Type*} [CommRing R] (w v z : Equiv.Perm (Fin n)) :
    equivSchubertClass R w z * equivSchubertClass R v z =
      ∑ u : Equiv.Perm (Fin n), equivSchubertCoeff R w v u * equivSchubertClass R u z := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom R))
    (equivSchubertClass_mul_eq_sum_int w v z)
  simpa only [map_mul, map_sum, map_equivSchubertClass, ← equivSchubertCoeff_def] using h

/-- **Atiyah–Bott integral formula for structure constants** over any integral domain `R`:
$c_{w, v}^u = \int_{\mathrm{Fl}(n)} [X_w]_T [X_v]_T [X^u]_T$. -/
theorem algebraMap_equivSchubertCoeff_eq_flagPushPt {R : Type*} [CommRing R] [IsDomain R]
    (w v u : Equiv.Perm (Fin n)) :
    algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n) (equivSchubertCoeff R w v u) =
      flagPushPt R (fun z ↦ algebraMap _ (EquivFrac R n)
        (equivSchubertClass R w z * equivSchubertClass R v z * equivOppSchubertClass R u z)) := by
  rw [flagPushPt_def]
  have hexp : ∀ z : Equiv.Perm (Fin n),
      algebraMap _ (EquivFrac R n)
        (equivSchubertClass R w z * equivSchubertClass R v z * equivOppSchubertClass R u z) /
        algebraMap _ (EquivFrac R n) (flagEulerClass R z) =
        ∑ y : Equiv.Perm (Fin n),
          algebraMap _ (EquivFrac R n) (equivSchubertCoeff R w v y) *
            (algebraMap _ (EquivFrac R n)
              (equivSchubertClass R y z * equivOppSchubertClass R u z) /
              algebraMap _ (EquivFrac R n) (flagEulerClass R z)) := fun z ↦ by
    rw [equivSchubertClass_mul_eq_sum (R := R) w v z, Finset.sum_mul, map_sum,
      div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_assoc, map_mul]; ring
  rw [Finset.sum_congr rfl fun z _ ↦ hexp z, Finset.sum_comm]
  have hinner : ∀ y : Equiv.Perm (Fin n),
      (∑ z : Equiv.Perm (Fin n),
        algebraMap _ (EquivFrac R n) (equivSchubertCoeff R w v y) *
          (algebraMap _ (EquivFrac R n)
            (equivSchubertClass R y z * equivOppSchubertClass R u z) /
            algebraMap _ (EquivFrac R n) (flagEulerClass R z))) =
        if y = u then algebraMap _ (EquivFrac R n) (equivSchubertCoeff R w v u) else 0 := fun y ↦ by
    rw [← Finset.mul_sum, ← flagPushPt_def, flagPushPt_equivSchubertClass_mul_opp]
    split_ifs with hyu
    · subst hyu; rw [mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun y _ ↦ hinner y, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ u)]

end StructureConstants

/-! ### Section 4: Projective Subspace Classes and `flagToProjPush` Recurrence -/

section FlagToProjPush

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R) in
/-- Equivariant cohomology class $[L_S]_T \in H^*_T(\mathbb{P}^{n-1})$ of the $T$-invariant
coordinate subspace spanned by $\{e_k : k \in S\}$:
$[L_S]_T(x) = \prod_{l \notin S} (t_l - t_x)$ if $x \in S$, and $0$ otherwise. -/
noncomputable def projSubspaceClass (S : Finset (Fin n)) (x : Fin n) : MvPolynomial (Fin n) R :=
  if x ∈ S then ∏ l ∈ Sᶜ, (X l - X x) else 0

lemma projSubspaceClass_def (S : Finset (Fin n)) (x : Fin n) :
    projSubspaceClass R S x = if x ∈ S then ∏ l ∈ Sᶜ, (X l - X x) else 0 := rfl

lemma projSubspaceClass_of_mem {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) :
    projSubspaceClass R S x = ∏ l ∈ Sᶜ, (X l - X x) := ite_eq_left hx

lemma projSubspaceClass_of_notMem {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) :
    projSubspaceClass R S x = 0 := ite_eq_right hx

lemma rename_swap_projSubspaceClass (r : Fin (n - 1)) (S : Finset (Fin n)) (x : Fin n) :
    rename (transposition r) (projSubspaceClass R S (transposition r x)) =
      projSubspaceClass R (S.image (transposition r)) x := by
  have hmem : ∀ y : Fin n, transposition r y ∈ S ↔ y ∈ S.image (transposition r) := fun y ↦ by
    rw [Finset.mem_image]
    constructor
    · intro h; exact ⟨transposition r y, h, transposition_apply_transposition r y⟩
    · rintro ⟨z, hz, rfl⟩; rwa [transposition_apply_transposition]
  rw [projSubspaceClass_def, projSubspaceClass_def]
  by_cases hx : transposition r x ∈ S
  · rw [ite_eq_left hx, ite_eq_left ((hmem x).mp hx), map_prod]
    refine Finset.prod_bij (fun l _ ↦ transposition r l) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_compl] at hl ⊢
      intro h; exact hl ((hmem (transposition r l)).mpr h |> fun h' ↦ by
        rwa [transposition_apply_transposition] at h')
    · intro _ _ _ _ h; exact (transposition r).injective h
    · intro l hl
      refine ⟨transposition r l, ?_, transposition_apply_transposition r l⟩
      rw [Finset.mem_compl] at hl ⊢
      intro h; exact hl ((hmem l).mp h)
    · intro l _; simp [rename_X, transposition_apply_transposition]
  · rw [ite_eq_right hx, ite_eq_right (mt (hmem x).mpr hx), map_zero]

/-- **Divided-difference action on `[L_S]_T`**:
- If `strand r ∈ S ↔ strandSucc r ∈ S`, then `s_r([L_S]_T) = [L_S]_T` (difference is `0`).
- If `strand r ∈ S` and `strandSucc r ∉ S`, then
  `[L_S]_T(x) - s_r([L_S]_T(s_r x)) = (t_{r+1} - t_r) · [L_{S ∪ {r+1}}]_T(x)`.
- If `strand r ∉ S` and `strandSucc r ∈ S`, then
  `[L_S]_T(x) - s_r([L_S]_T(s_r x)) = (t_r - t_{r+1}) · [L_{S ∪ {r}}]_T(x)`. -/
theorem projSubspaceClass_sub_rename_swap (r : Fin (n - 1)) (S : Finset (Fin n)) (x : Fin n) :
    projSubspaceClass R S x -
        rename (transposition r) (projSubspaceClass R S (transposition r x)) =
      if strand r ∈ S then
        if strandSucc r ∈ S then 0
        else (X (strandSucc r) - X (strand r)) * projSubspaceClass R (insert (strandSucc r) S) x
      else
        if strandSucc r ∈ S then
          (X (strand r) - X (strandSucc r)) * projSubspaceClass R (insert (strand r) S) x
        else 0 := by
  rw [rename_swap_projSubspaceClass]
  have hswap_r : transposition r (strand r) = strandSucc r := by
    rw [transposition_eq_swap, Equiv.swap_apply_left]
  have hswap_r1 : transposition r (strandSucc r) = strand r := by
    rw [transposition_eq_swap, Equiv.swap_apply_right]
  have hne : strand r ≠ strandSucc r := strand_ne_strandSucc r
  by_cases h1 : strand r ∈ S <;> by_cases h2 : strandSucc r ∈ S
  · have himg : S.image (transposition r) = S := by
      ext y; rw [Finset.mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        by_cases hzr : z = strand r
        · subst hzr; rwa [hswap_r]
        · by_cases hzr1 : z = strandSucc r
          · subst hzr1; rwa [hswap_r1]
          · rwa [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hzr hzr1]
      · intro hy
        refine ⟨transposition r y, ?_, transposition_apply_transposition r y⟩
        by_cases hyr : y = strand r
        · subst hyr; rwa [hswap_r]
        · by_cases hyr1 : y = strandSucc r
          · subst hyr1; rwa [hswap_r1]
          · rwa [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hyr hyr1]
    rw [ite_eq_left h1, ite_eq_left h2, himg, sub_self]
  · rw [ite_eq_left h1, ite_eq_right h2]
    let S' := insert (strandSucc r) S
    let img := S.image (transposition r)
    have himg : img = insert (strandSucc r) (S.erase (strand r)) := by
      ext y; simp only [img, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨z, hz, rfl⟩
        by_cases hzr : z = strand r
        · left; rw [hzr, hswap_r]
        · have hzr1 : z ≠ strandSucc r := fun h ↦ h2 (h ▸ hz)
          right; rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hzr hzr1]; exact ⟨hzr, hz⟩
      · rintro (rfl | ⟨hy1, hyS⟩)
        · exact ⟨strand r, h1, hswap_r⟩
        · have hy2 : y ≠ strandSucc r := fun h ↦ h2 (h ▸ hyS)
          exact ⟨y, hyS, by rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hy1 hy2]⟩
    have hr_not_S'c : strand r ∉ S'ᶜ := by simp [S', h1]
    have hr1_not_S'c : strandSucc r ∉ S'ᶜ := by simp [S']
    have hcomp1 : Sᶜ = insert (strandSucc r) S'ᶜ := by
      ext l; simp only [S', Finset.mem_compl, Finset.mem_insert]
      by_cases hl : l = strandSucc r <;> simp [hl, h2]
    have hcomp2 : imgᶜ = insert (strand r) S'ᶜ := by
      ext l; simp only [himg, S', Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
      by_cases hl : l = strandSucc r <;> by_cases hl' : l = strand r <;> simp_all
    by_cases hxS' : x ∈ S'
    · by_cases hxr : x = strand r
      · subst hxr
        have hx_img : strand r ∉ img := by simp [himg, hne]
        rw [projSubspaceClass_of_mem h1, projSubspaceClass_of_notMem hx_img,
          projSubspaceClass_of_mem hxS', hcomp1, Finset.prod_insert hr1_not_S'c, sub_zero]
      · by_cases hxr1 : x = strandSucc r
        · subst hxr1
          have hx_img : strandSucc r ∈ img := by simp [himg]
          rw [projSubspaceClass_of_notMem h2, projSubspaceClass_of_mem hx_img,
            projSubspaceClass_of_mem hxS', hcomp2, Finset.prod_insert hr_not_S'c]; ring
        · have hxS : x ∈ S := (Finset.mem_insert.mp hxS').resolve_left hxr1
          have hx_img : x ∈ img := by simp [himg, hxr, hxS]
          rw [projSubspaceClass_of_mem hxS, projSubspaceClass_of_mem hx_img,
            projSubspaceClass_of_mem hxS', hcomp1, hcomp2,
            Finset.prod_insert hr1_not_S'c, Finset.prod_insert hr_not_S'c]; ring
    · have hxS : x ∉ S := fun h ↦ hxS' (Finset.mem_insert_of_mem h)
      have hx_img : x ∉ img := by
        rw [himg, Finset.mem_insert, Finset.mem_erase]; rintro (rfl | ⟨_, h⟩)
        · exact hxS' (Finset.mem_insert_self _ _)
        · exact hxS h
      rw [projSubspaceClass_of_notMem hxS, projSubspaceClass_of_notMem hx_img,
        projSubspaceClass_of_notMem hxS']; simp
  · rw [ite_eq_right h1, ite_eq_left h2]
    let S' := insert (strand r) S
    let img := S.image (transposition r)
    have himg : img = insert (strand r) (S.erase (strandSucc r)) := by
      ext y; simp only [img, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨z, hz, rfl⟩
        by_cases hzr1 : z = strandSucc r
        · left; rw [hzr1, hswap_r1]
        · have hzr : z ≠ strand r := fun h ↦ h1 (h ▸ hz)
          right; rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hzr hzr1]; exact ⟨hzr1, hz⟩
      · rintro (rfl | ⟨hy2, hyS⟩)
        · exact ⟨strandSucc r, h2, hswap_r1⟩
        · have hy1 : y ≠ strand r := fun h ↦ h1 (h ▸ hyS)
          exact ⟨y, hyS, by rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hy1 hy2]⟩
    have hr_not_S'c : strand r ∉ S'ᶜ := by simp [S']
    have hr1_not_S'c : strandSucc r ∉ S'ᶜ := by simp [S', h2]
    have hcomp1 : Sᶜ = insert (strand r) S'ᶜ := by
      ext l; simp only [S', Finset.mem_compl, Finset.mem_insert]
      by_cases hl : l = strand r <;> simp [hl, h1]
    have hcomp2 : imgᶜ = insert (strandSucc r) S'ᶜ := by
      ext l; simp only [himg, S', Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
      by_cases hl : l = strandSucc r <;> by_cases hl' : l = strand r <;> simp_all
    by_cases hxS' : x ∈ S'
    · by_cases hxr1 : x = strandSucc r
      · subst hxr1
        have hx_img : strandSucc r ∉ img := by simp [himg, hne.symm]
        rw [projSubspaceClass_of_mem h2, projSubspaceClass_of_notMem hx_img,
          projSubspaceClass_of_mem hxS', hcomp1, Finset.prod_insert hr_not_S'c, sub_zero]
      · by_cases hxr : x = strand r
        · subst hxr
          have hx_img : strand r ∈ img := by simp [himg]
          rw [projSubspaceClass_of_notMem h1, projSubspaceClass_of_mem hx_img,
            projSubspaceClass_of_mem hxS', hcomp2, Finset.prod_insert hr1_not_S'c]; ring
        · have hxS : x ∈ S := (Finset.mem_insert.mp hxS').resolve_left hxr
          have hx_img : x ∈ img := by simp [himg, hxr1, hxS]
          rw [projSubspaceClass_of_mem hxS, projSubspaceClass_of_mem hx_img,
            projSubspaceClass_of_mem hxS', hcomp1, hcomp2,
            Finset.prod_insert hr_not_S'c, Finset.prod_insert hr1_not_S'c]; ring
    · have hxS : x ∉ S := fun h ↦ hxS' (Finset.mem_insert_of_mem h)
      have hx_img : x ∉ img := by
        rw [himg, Finset.mem_insert, Finset.mem_erase]; rintro (rfl | ⟨_, h⟩)
        · exact hxS' (Finset.mem_insert_self _ _)
        · exact hxS h
      rw [projSubspaceClass_of_notMem hxS, projSubspaceClass_of_notMem hx_img,
        projSubspaceClass_of_notMem hxS']; simp
  · have himg : S.image (transposition r) = S := by
      ext y; rw [Finset.mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzr : z ≠ strand r := fun h ↦ h1 (h ▸ hz)
        have hzr1 : z ≠ strandSucc r := fun h ↦ h2 (h ▸ hz)
        rwa [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hzr hzr1]
      · intro hy
        have hyr : y ≠ strand r := fun h ↦ h1 (h ▸ hy)
        have hyr1 : y ≠ strandSucc r := fun h ↦ h2 (h ▸ hy)
        exact ⟨y, hy, by rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hyr hyr1]⟩
    rw [ite_eq_right h1, ite_eq_right h2, himg, sub_self]

variable [IsDomain R]

variable (R) in
/-- Composite localization pushforward $\psi_* \pi^* \varphi_* : H^*_T(\mathrm{Fl}(n)) \to
H^*_T(\mathbb{P}^{n - 1})$ through the Grassmannian $G(m, n)$ and $\mathrm{Fl}(1, m; n)$. -/
noncomputable def flagToProjPush (m : ℕ) (f : Equiv.Perm (Fin n) → EquivFrac R n) :
    Fin n → EquivFrac R n :=
  partialToProjPush R m (partialToGrassPull R m (flagToGrassPush R m f))

lemma flagToProjPush_def (m : ℕ) (f : Equiv.Perm (Fin n) → EquivFrac R n) (x : Fin n) :
    flagToProjPush R m f x =
      partialToProjPush R m (partialToGrassPull R m (flagToGrassPush R m f)) x := rfl

/-- Equivariance of `flagToProjPush` under swapping torus parameters `t_r ↔ t_{r+1}`. -/
lemma renameSwapFrac_flagToProjPush (m : ℕ) (r : Fin (n - 1))
    (f : Equiv.Perm (Fin n) → EquivFrac R n) (x : Fin n) :
    renameSwapFrac R r (flagToProjPush R m f (transposition r x)) =
      flagToProjPush R m (fun v ↦ renameSwapFrac R r (f (transposition r.rev * v))) x := by
  simp only [flagToProjPush_def, partialToProjPush, partialToGrassPull, flagToGrassPush_def,
    map_sum]
  let eGrass : {I : Finset (Fin n) // I.card = m} ≃ {I : Finset (Fin n) // I.card = m} :=
    { toFun := fun I ↦ ⟨I.1.image (transposition r), by
        rw [Finset.card_image_of_injective _ (transposition r).injective, I.2]⟩
      invFun := fun I ↦ ⟨I.1.image (transposition r), by
        rw [Finset.card_image_of_injective _ (transposition r).injective, I.2]⟩
      left_inv := fun I ↦ Subtype.ext <| by
        ext y; simp [Finset.mem_image, transposition_apply_transposition]
      right_inv := fun I ↦ Subtype.ext <| by
        ext y; simp [Finset.mem_image, transposition_apply_transposition] }
  refine Fintype.sum_equiv eGrass _ _ fun I ↦ ?_
  have hmem : transposition r x ∈ I.1 ↔ x ∈ (eGrass I).1 := by
    simp only [eGrass, Equiv.coe_fn_mk, Finset.mem_image]
    constructor
    · intro h; exact ⟨transposition r x, h, transposition_apply_transposition r x⟩
    · rintro ⟨y, hy, rfl⟩; rwa [transposition_apply_transposition]
  by_cases hx : transposition r x ∈ I.1
  · rw [dite_eq_left hx, dite_eq_left (hmem.mp hx), map_div₀, renameSwapFrac_algebraMap, map_sum]
    congr 1
    · refine Finset.sum_bij (fun v _ ↦ transposition r.rev * v) ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [grassFixedPt_transposition_mul, hv.2]; rfl
      · intro _ _ _ _ h; exact mul_left_cancel h
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨transposition r.rev * v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by simp [← mul_assoc, transposition_mul_self]⟩
        rw [grassFixedPt_transposition_mul, hv.2]
        ext y; simp [eGrass, Finset.mem_image, transposition_apply_transposition]
      · intro v _
        rw [map_div₀, renameSwapFrac_algebraMap]
        congr 1
        · congr 1; simp [← mul_assoc, transposition_mul_self]
        · have heul : rename (transposition r) (flagToGrassFiberEuler R m v) =
              flagToGrassFiberEuler R m (transposition r.rev * v) := by
            simpa [← mul_assoc, transposition_mul_self] using
              rename_swap_flagToGrassFiberEuler (R := R) m r (transposition r.rev * v)
          rw [heul]
    · have heul : rename (transposition r) (partialToProjFiberEuler R (transposition r x) I.1) =
          partialToProjFiberEuler R x (eGrass I).1 := by
        have h := rename_swap_partialToProjFiberEuler (R := R) r x (eGrass I).1
        have hI : (eGrass I).1.image (transposition r) = I.1 := by
          ext y; simp [eGrass, Finset.mem_image, transposition_apply_transposition]
        rwa [hI] at h
      rw [heul]
  · rw [dite_eq_right hx, dite_eq_right (mt hmem.mpr hx), map_zero]

/-- **Base case at `w = Fin.revPerm`**:
$\psi_* \pi^* \varphi_* ([X_{w_0}]_T [X^u]_T)(x) = \delta_{u, w_0} \cdot [L_{\{k < m\}}]_T(x)$. -/
theorem flagToProjPush_revPerm_mul_opp {m : ℕ} (hm : m ≤ n) (u : Equiv.Perm (Fin n)) (x : Fin n) :
    flagToProjPush R m (fun v ↦ algebraMap _ (EquivFrac R n)
        (equivSchubertClass R Fin.revPerm v * equivOppSchubertClass R u v)) x =
      if u = Fin.revPerm then
        algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)
          (projSubspaceClass R (Finset.univ.filter fun k : Fin n ↦ k.val < m) x)
      else 0 := by
  have hw0 := Equiv.Perm.isLongest_revPerm n
  let I₀ : {I : Finset (Fin n) // I.card = m} :=
    ⟨grassFixedPt m (Fin.revPerm : Equiv.Perm (Fin n)), card_grassFixedPt hm Fin.revPerm⟩
  have hI₀_val : I₀.1 = Finset.univ.filter fun k : Fin n ↦ k.val < m := grassFixedPt_revPerm m
  have hgrass : ∀ I : {I : Finset (Fin n) // I.card = m},
      flagToGrassPush R m (fun v ↦ algebraMap _ (EquivFrac R n)
        (equivSchubertClass R Fin.revPerm v * equivOppSchubertClass R u v)) I =
      if I = I₀ then
        algebraMap _ (EquivFrac R n)
          (grassEulerClass R I₀.1 * equivOppSchubertClass R u Fin.revPerm)
      else 0 := fun I ↦ by
    rw [flagToGrassPush_def]
    have hterm : ∀ v : Equiv.Perm (Fin n),
        algebraMap _ (EquivFrac R n)
            (equivSchubertClass R Fin.revPerm v * equivOppSchubertClass R u v) /
          algebraMap _ (EquivFrac R n) (flagToGrassFiberEuler R m v) =
        if v = Fin.revPerm then
          algebraMap _ (EquivFrac R n)
            (grassEulerClass R I₀.1 * equivOppSchubertClass R u Fin.revPerm)
        else 0 := fun v ↦ by
      rw [equivSchubertClass_revPerm]
      split_ifs with hv
      · subst hv
        have heul : flagEulerClass R (Fin.revPerm : Equiv.Perm (Fin n)) =
            ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (X p.2 - X p.1) := by
          rw [flagEulerClass_def]; exact Finset.prod_congr rfl fun p _ ↦ by simp
        rw [← heul, flagEulerClass_eq_mul_grassEulerClass m Fin.revPerm, mul_assoc,
          mul_comm (flagToGrassFiberEuler R m Fin.revPerm), ← mul_assoc, map_mul,
          mul_div_cancel_right₀ _
            (algebraMap_ne_zero (flagToGrassFiberEuler_ne_zero (R := R) m Fin.revPerm))]
      · rw [zero_mul, map_zero, zero_div]
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_ite_eq']
    by_cases hI : I = I₀
    · subst hI
      have hmem : (Fin.revPerm : Equiv.Perm (Fin n)) ∈
          Finset.univ.filter (fun v : Equiv.Perm (Fin n) ↦ grassFixedPt m v = I₀.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [ite_eq_left rfl, ite_eq_left hmem]
    · have hnot : (Fin.revPerm : Equiv.Perm (Fin n)) ∉
          Finset.univ.filter (fun v : Equiv.Perm (Fin n) ↦ grassFixedPt m v = I.1) :=
        fun h ↦ hI (Subtype.ext (Finset.mem_filter.mp h).2.symm)
      rw [ite_eq_right hI, ite_eq_right hnot]
  rw [flagToProjPush_def, partialToProjPush]
  have hsum_term : ∀ I : {I : Finset (Fin n) // I.card = m},
      (if hx : x ∈ I.1 then
        partialToGrassPull R m (flagToGrassPush R m (fun v ↦ algebraMap _ (EquivFrac R n)
          (equivSchubertClass R Fin.revPerm v * equivOppSchubertClass R u v))) ⟨(x, I), hx⟩ /
        algebraMap _ (EquivFrac R n) (partialToProjFiberEuler R x I.1)
      else 0) =
      if I = I₀ then
        if x ∈ I₀.1 then
          algebraMap _ (EquivFrac R n)
            (grassEulerClass R I₀.1 * equivOppSchubertClass R u Fin.revPerm) /
          algebraMap _ (EquivFrac R n) (partialToProjFiberEuler R x I₀.1)
        else 0
      else 0 := fun I ↦ by
    simp only [partialToGrassPull, hgrass I]
    by_cases hI : I = I₀
    · subst hI
      by_cases hx : x ∈ I₀.1
      · rw [dite_eq_left hx, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hx]
      · rw [dite_eq_right hx, ite_eq_left rfl, ite_eq_right hx]
    · rw [ite_eq_right hI, ite_eq_right hI]
      by_cases hx : x ∈ I.1
      · rw [dite_eq_left hx, zero_div]
      · rw [dite_eq_right hx]
  rw [Finset.sum_congr rfl fun I _ ↦ hsum_term I, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ I₀)]
  have hopp : equivOppSchubertClass R u Fin.revPerm = if u = Fin.revPerm then 1 else 0 := by
    rw [equivOppSchubertClass_def, hw0.mul_self]
    by_cases hu : u = Fin.revPerm
    · subst hu; rw [ite_eq_left rfl, hw0.mul_self, equivSchubertClass_one, map_one]
    · rw [ite_eq_right hu]
      have hne1 : (Fin.revPerm : Equiv.Perm (Fin n)) * u ≠ 1 := fun h1 ↦ hu <| by
        have := congrArg ((Fin.revPerm : Equiv.Perm (Fin n)) * ·) h1
        simpa [← mul_assoc, hw0.mul_self] using this
      have hnot : ¬ (permCoxeterSystem n).BruhatLE (Fin.revPerm * u) 1 := fun hle ↦
        hne1 ((permCoxeterSystem n).bruhatLE_one_iff.mp hle)
      rw [equivSchubertClass_eq_zero_of_not_bruhatLE hnot, map_zero]
  rw [hopp]
  by_cases hu : u = Fin.revPerm
  · rw [ite_eq_left hu, ite_eq_left hu, mul_one]
    by_cases hx : x ∈ I₀.1
    · rw [ite_eq_left hx, ← hI₀_val, projSubspaceClass_of_mem hx]
      have hfac : grassEulerClass R I₀.1 =
          (∏ l ∈ I₀.1ᶜ, (X l - X x)) * partialToProjFiberEuler R x I₀.1 := by
        rw [grassEulerClass_def, partialToProjFiberEuler_def, ← Finset.mul_prod_erase I₀.1 _ hx]
      rw [hfac, map_mul, mul_div_cancel_right₀ _
        (algebraMap_ne_zero (partialToProjFiberEuler_ne_zero (R := R) x I₀.1))]
    · rw [ite_eq_right hx, ← hI₀_val, projSubspaceClass_of_notMem hx, map_zero]
  · rw [ite_eq_right hu, ite_eq_right hu, mul_zero, map_zero, zero_div, ite_self]

/-- **Divided-difference recurrence for `flagToProjPush`** (`D_r`-operator formula):
if $\ell(s_{r'} w) < \ell(w)$, then setting
$G_{w, u}(x) := \psi_* \pi^* \varphi_* ([X_w]_T [X^u]_T)(x)$,
$$(t_{r+1} - t_r) \cdot G_{s_{r'} w, u}(x) = \bigl(G_{w, u}(x) - s_r(G_{w, u}(s_r x))\bigr) +
\begin{cases}
(t_{r+1} - t_r) \cdot s_r(G_{w, s_{r'} u}(s_r x)) & \text{if } \ell(u) < \ell(s_{r'} u), \\
0 & \text{otherwise.}
\end{cases}$$ -/
theorem flagToProjPush_schubert_mul_opp_step (m : ℕ) (w u : Equiv.Perm (Fin n))
    (r : Fin (n - 1))
    (hlt : (permCoxeterSystem n).length (transposition r.rev * w) <
      (permCoxeterSystem n).length w) (x : Fin n) :
    algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n) (X (strandSucc r) - X (strand r)) *
        flagToProjPush R m (fun v ↦ algebraMap _ (EquivFrac R n)
          (equivSchubertClass R (transposition r.rev * w) v * equivOppSchubertClass R u v)) x =
      (flagToProjPush R m (fun v ↦ algebraMap _ (EquivFrac R n)
          (equivSchubertClass R w v * equivOppSchubertClass R u v)) x -
        renameSwapFrac R r (flagToProjPush R m (fun v ↦ algebraMap _ (EquivFrac R n)
          (equivSchubertClass R w v * equivOppSchubertClass R u v)) (transposition r x))) +
      if (permCoxeterSystem n).length u < (permCoxeterSystem n).length (transposition r.rev * u)
      then algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n) (X (strandSucc r) - X (strand r)) *
        renameSwapFrac R r (flagToProjPush R m (fun v ↦ algebraMap _ (EquivFrac R n)
          (equivSchubertClass R w v * equivOppSchubertClass R (transposition r.rev * u) v))
          (transposition r x))
      else 0 := by
  let α : EquivFrac R n :=
    algebraMap _ (EquivFrac R n) (X (strandSucc r) - X (strand r) : MvPolynomial (Fin n) R)
  have hpoint : ∀ v : Equiv.Perm (Fin n),
      α * algebraMap _ (EquivFrac R n)
          (equivSchubertClass R (transposition r.rev * w) v * equivOppSchubertClass R u v) =
        (algebraMap _ (EquivFrac R n) (equivSchubertClass R w v * equivOppSchubertClass R u v) -
          renameSwapFrac R r (algebraMap _ (EquivFrac R n)
            (equivSchubertClass R w (transposition r.rev * v) *
              equivOppSchubertClass R u (transposition r.rev * v)))) +
        if (permCoxeterSystem n).length u < (permCoxeterSystem n).length (transposition r.rev * u)
        then α * renameSwapFrac R r (algebraMap _ (EquivFrac R n)
            (equivSchubertClass R w (transposition r.rev * v) *
              equivOppSchubertClass R (transposition r.rev * u) (transposition r.rev * v)))
        else 0 := fun v ↦ by
    have hw_step := equivSchubertClass_sub_rename_swap (R := R) w v r
    rw [ite_eq_left hlt] at hw_step
    have hu_step := equivOppSchubertClass_sub_rename_swap (R := R) u (transposition r.rev * v) r
    simp only [← mul_assoc, transposition_mul_self, one_mul] at hu_step
    have hu_step' := congrArg (rename (transposition r)) hu_step
    have hren_self : ∀ p : MvPolynomial (Fin n) R,
        rename (transposition r) (rename (transposition r) p) = p := fun p ↦ by
      rw [rename_rename, show (transposition r ∘ transposition r : Fin n → Fin n) = id from
        funext (transposition_apply_transposition r), rename_id_apply]
    rw [map_sub, hren_self] at hu_step'
    have hpoly : (X (strandSucc r) - X (strand r)) *
        (equivSchubertClass R (transposition r.rev * w) v * equivOppSchubertClass R u v) =
        (equivSchubertClass R w v * equivOppSchubertClass R u v -
          rename (transposition r)
            (equivSchubertClass R w (transposition r.rev * v) *
              equivOppSchubertClass R u (transposition r.rev * v))) +
        if (permCoxeterSystem n).length u < (permCoxeterSystem n).length (transposition r.rev * u)
        then (X (strandSucc r) - X (strand r)) *
          rename (transposition r)
            (equivSchubertClass R w (transposition r.rev * v) *
              equivOppSchubertClass R (transposition r.rev * u) (transposition r.rev * v))
        else 0 := by
      split_ifs at hu_step' ⊢
      · have hsub_ren : rename (transposition r) (X (strand r) - X (strandSucc r) :
            MvPolynomial (Fin n) R) = X (strandSucc r) - X (strand r) := by
          rw [map_sub, rename_X, rename_X, transposition_eq_swap,
            Equiv.swap_apply_left, Equiv.swap_apply_right]
        rw [map_mul, hsub_ren] at hu_step'
        rw [map_mul, map_mul]
        linear_combination
          equivOppSchubertClass R u v * hw_step.symm +
          rename (transposition r) (equivSchubertClass R w (transposition r.rev * v)) * hu_step'
      · rw [map_zero] at hu_step'
        rw [map_mul, add_zero]
        linear_combination
          equivOppSchubertClass R u v * hw_step.symm +
          rename (transposition r) (equivSchubertClass R w (transposition r.rev * v)) * hu_step'
    have hmap := congrArg (algebraMap (MvPolynomial (Fin n) R) (EquivFrac R n)) hpoly
    split_ifs at hmap ⊢
    · simp only [map_add, map_sub, map_mul, ← renameSwapFrac_algebraMap] at hmap ⊢
      simpa only [α, map_sub] using hmap
    · simp only [add_zero, map_sub, map_mul, ← renameSwapFrac_algebraMap] at hmap ⊢
      simpa only [α, map_sub] using hmap
  rw [renameSwapFrac_flagToProjPush, renameSwapFrac_flagToProjPush]
  have hlin_mul : ∀ (c : EquivFrac R n) (f : Equiv.Perm (Fin n) → EquivFrac R n),
      c * flagToProjPush R m f x = flagToProjPush R m (fun v ↦ c * f v) x := fun c f ↦ by
    simp only [flagToProjPush_def, partialToProjPush, partialToGrassPull, flagToGrassPush_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    split_ifs with hx
    · rw [← mul_div_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun v _ ↦ (mul_div_assoc _ _ _).symm
    · rw [mul_zero]
  have hlin_sub : ∀ f g : Equiv.Perm (Fin n) → EquivFrac R n,
      flagToProjPush R m f x - flagToProjPush R m g x =
        flagToProjPush R m (fun v ↦ f v - g v) x := fun f g ↦ by
    simp only [flagToProjPush_def, partialToProjPush, partialToGrassPull, flagToGrassPush_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    split_ifs with hx
    · rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun v _ ↦ (sub_div _ _ _).symm
    · rw [sub_self]
  have hlin_add : ∀ f g : Equiv.Perm (Fin n) → EquivFrac R n,
      flagToProjPush R m f x + flagToProjPush R m g x =
        flagToProjPush R m (fun v ↦ f v + g v) x := fun f g ↦ by
    simp only [flagToProjPush_def, partialToProjPush, partialToGrassPull, flagToGrassPush_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    split_ifs with hx
    · rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun v _ ↦ (add_div _ _ _).symm
    · rw [add_zero]
  split_ifs with hlu
  · rw [hlin_mul, hlin_mul, hlin_sub, hlin_add]
    congr 1; ext v
    have hp := hpoint v
    rw [ite_eq_left hlu] at hp
    exact hp
  · rw [add_zero, hlin_mul, hlin_sub]
    congr 1; ext v
    have hp := hpoint v
    rw [ite_eq_right hlu, add_zero] at hp
    exact hp

end FlagToProjPush

end AlgebraicGeometry.EquivariantFlag
