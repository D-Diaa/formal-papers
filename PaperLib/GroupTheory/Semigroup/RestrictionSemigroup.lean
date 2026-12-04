module

public import PaperLib.GroupTheory.Semigroup.LeftAmple

import Mathlib.Algebra.Group.ULift

/-!
# Extended Green Relations $\widetilde{\mathcal{R}}$ and Left Restriction $(2, 1)$-Algebras

Reusable algebraic infrastructure—all proved under standard Lean axioms—for the extended Green
right relation $\widetilde{\mathcal{R}}$, weakly left adequate semigroups, weakly left ample
(weakly left $E$-ample) semigroups, commutative and finite commutative collapse theorems,
Gould's variety of left restriction $(2, 1)$-algebras, $E(S)$-full left restriction unary
operations, bridges from left ample and inverse semigroups, and separating counterexamples:

1. **Extended Green right relation $\widetilde{\mathcal{R}}$**: `PaperLib.Semigroup.GreenRTilde`
   ($\forall e \in E(S),\; e a = a \iff e b = b$), equivalence-relation API,
   `PaperLib.MulEquiv.greenRTilde_iff`, idempotent characterization, uniqueness per
   $\widetilde{\mathcal{R}}$-class under commuting idempotents, inclusion
   $\mathcal{R} \subseteq \mathcal{R}^* \subseteq \widetilde{\mathcal{R}}$, and collapse on
   regular semigroups.
2. **Weakly left adequate and weakly left ample semigroups**:
   `PaperLib.Semigroup.IsWeaklyLeftAdequate` (commuting idempotents and abundance for
   $\widetilde{\mathcal{R}}$), `PaperLib.Semigroup.IsWeaklyLeftAmple` (also requiring
   $\widetilde{\mathcal{R}}$ to be a left congruence and the left ample law $a e = (a e)^+ a$),
   canonical unary operations `plus`, principal left ideal laws, commutative characterizations,
   and finite commutative collapse to regularity and left ampleness.
3. **Left restriction $(2, 1)$-algebras, $E(S)$-fullness, and left ample bridges**:
   `PaperLib.Semigroup.IsLeftRestrictionUnaryOp` (Gould's four identities (LR1)--(LR4):
   $u(a) a = a$, $u(a) u(b) = u(b) u(a)$, $u(u(a) b) = u(a) u(b)$, and $a u(b) = u(a b) a$),
   `PaperLib.Semigroup.IsFullLeftRestrictionUnaryOp`, closure under $u$-closed subsemigroups
   and products, equivalence with `IsWeaklyLeftAmple`, and bridges from
   `_root_.Semigroup.IsLeftAmple` and `_root_.InverseSemigroup`.
4. **Separating counterexamples**: $3$-element commutative monoid $M_3 = \{0, 1, \varepsilon\}$
   separating $\mathcal{R}^*$ from $\widetilde{\mathcal{R}}$ and weakly left adequate from weakly
   left ample; $4$-element commutative monoid $M_4$ breaking idempotent left-multiplier
   compatibility of $\widetilde{\mathcal{R}}$; $7$-element noncommutative transformation monoid
   $S_7$ and infinite commutative unipotent monoid $M_\infty$ separating weakly left ample from
   left ample semigroups.

## Main declarations

- `PaperLib.Semigroup.GreenRTilde`, `PaperLib.Semigroup.greenRTildeSetoid`,
  `PaperLib.Semigroup.greenRTilde_equivalence`, `PaperLib.MulEquiv.greenRTilde_iff`,
  `PaperLib.Semigroup.greenRTilde_idempotent_iff`,
  `PaperLib.Semigroup.eq_of_greenRTilde_of_isIdempotentElem`,
  `PaperLib.Semigroup.GreenRStar.greenRTilde`, `PaperLib.Semigroup.GreenR.greenRTilde`,
  `PaperLib.Semigroup.IsRegular.greenRTilde_iff_greenR`,
  `PaperLib.Semigroup.IsRegular.greenRTilde_iff_greenRStar`.
- `PaperLib.Semigroup.IsWeaklyLeftAdequate`, `PaperLib.Semigroup.IsWeaklyLeftAdequate.plus`,
  `PaperLib.Semigroup.commSemigroup_isWeaklyLeftAdequate_iff`,
  `PaperLib.Semigroup.IsWeaklyLeftAdequate.ample_left_of_commSemigroup`,
  `PaperLib.MulEquiv.isWeaklyLeftAdequate_iff`, `PaperLib.MulEquiv.weaklyLeftAdequate_plus`.
- `PaperLib.Semigroup.IsWeaklyLeftAmple`,
  `PaperLib.Semigroup.IsWeaklyLeftAmple.toIsWeaklyLeftAdequate`,
  `PaperLib.Semigroup.IsWeaklyLeftAmple.plus`,
  `PaperLib.Semigroup.IsWeaklyLeftAmple.greenRTilde_mul_left`,
  `PaperLib.Semigroup.IsWeaklyLeftAmple.ample_left`,
  `PaperLib.Semigroup.IsWeaklyLeftAmple.plus_mul_left`,
  `PaperLib.Semigroup.IsWeaklyLeftAmple.plus_mul_eq_mul_plus`,
  `PaperLib.Semigroup.IsWeaklyLeftAmple.mul_plus_eq_plus_mul_self`,
  `PaperLib.MulEquiv.isWeaklyLeftAmple_iff`, `PaperLib.MulEquiv.weaklyLeftAmple_plus`,
  `PaperLib.Semigroup.commSemigroup_isWeaklyLeftAmple_iff`,
  `PaperLib.Semigroup.IsWeaklyLeftAmple.plus_mul_of_commSemigroup`,
  `PaperLib.Semigroup.isRegular_of_commSemigroup_of_isWeaklyLeftAmple_of_finite`,
  `PaperLib.Semigroup.IsWeaklyLeftAmple.ppow_eq_plus_of_isIdempotentElem_of_commSemigroup`,
  `PaperLib.Semigroup.isLeftAmple_of_commSemigroup_of_isWeaklyLeftAmple_of_finite`.
- `PaperLib.Semigroup.IsLeftRestrictionUnaryOp`,
  `PaperLib.Semigroup.IsFullLeftRestrictionUnaryOp`,
  `PaperLib.Semigroup.isLeftRestrictionUnaryOp_subsemigroup`,
  `PaperLib.Semigroup.isFullLeftRestrictionUnaryOp_subsemigroup`,
  `PaperLib.Semigroup.isWeaklyLeftAmple_subsemigroup_of_plus_mem`,
  `PaperLib.Semigroup.isLeftRestrictionUnaryOp_pi`,
  `PaperLib.Semigroup.isFullLeftRestrictionUnaryOp_pi`,
  `PaperLib.Semigroup.isWeaklyLeftAmple_pi`,
  `PaperLib.Semigroup.IsFullLeftRestrictionUnaryOp.isWeaklyLeftAmple`,
  `PaperLib.Semigroup.IsWeaklyLeftAmple.isFullLeftRestrictionUnaryOp_plus`,
  `PaperLib.Semigroup.isWeaklyLeftAmple_iff_exists_isFullLeftRestrictionUnaryOp`,
  `PaperLib.Semigroup.IsWeaklyLeftAdequate.isFullLeftRestrictionUnaryOp_plus_iff`,
  `PaperLib.Semigroup.IsWeaklyLeftAdequate.isFullLeftRestrictionUnaryOp_plus_tfae`,
  `PaperLib.Semigroup.IsWeaklyLeftAdequate.plus_mul_eq_mul_plus_iff_idem_mul`,
  `PaperLib.Semigroup.IsLeftAmple.isFullLeftRestrictionUnaryOp_plus`,
  `PaperLib.Semigroup.IsLeftAmple.isWeaklyLeftAmple`,
  `PaperLib.Semigroup.IsLeftAmple.isWeaklyLeftAmple_plus_eq`,
  `PaperLib.InverseSemigroup.isWeaklyLeftAmple`,
  `PaperLib.InverseSemigroup.isWeaklyLeftAmple_plus_eq_mul_star`.
- `PaperLib.Semigroup.exists_greenRTilde_and_not_greenRStar`,
  `PaperLib.Semigroup.exists_isWeaklyLeftAdequate_and_not_isWeaklyLeftAmple`,
  `PaperLib.Semigroup.exists_isWeaklyLeftAdequate_and_not_mul_idem_greenRTilde`,
  `PaperLib.Semigroup.exists_isWeaklyLeftAmple_and_not_isLeftAmple`,
  `PaperLib.Semigroup.exists_commMonoid_isWeaklyLeftAmple_and_not_isLeftAmple`.

## References

- J. B. Fountain, *Adequate semigroups*, Proc. Edinb. Math. Soc. (2) **22** (1979), 113--125,
  `doi:10.1017/s0013091500016230`.
- J. B. Fountain, *Abundant semigroups*, Proc. London Math. Soc. (3) **44** (1982), 103--129,
  `doi:10.1112/plms/s3-44.1.103`.
- V. Gould, *Restriction and Ehresmann semigroups*, in: Proc. Int. Conf. Algebra 2010, World
  Scientific (2011), 265--288, `doi:10.1142/9789814366311_0018`.
- P. M. Higgins, *Techniques of Semigroup Theory*, Oxford University Press (1992),
  `doi:10.1093/oso/9780198535775.001.0001`, ISBN 978-0-19-853577-5.
- C. Hollings, *From right PP monoids to restriction semigroups: a survey*, Eur. J. Pure Appl.
  Math. **2** (2009), no. 1, 21--57.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific (1998),
  `doi:10.1142/3645`, ISBN 981-02-3316-7.
-/

public section

namespace PaperLib

open _root_.Semigroup

/-! ### 1. Extended Green Right Relation $\widetilde{\mathcal{R}}$ -/

namespace Semigroup

section GreenRTilde
variable {S : Type*} [Semigroup S]

/-- Extended Green right relation $a \mathrel{\widetilde{\mathcal{R}}} b$ on a semigroup $S$:
for every idempotent $e \in E(S)$, $e a = a \iff e b = b$. -/
@[expose] def GreenRTilde (a b : S) : Prop :=
  ∀ e : S, IsIdempotentElem e → (e * a = a ↔ e * b = b)

/-- Definitional unfolding of `PaperLib.Semigroup.GreenRTilde`. -/
lemma greenRTilde_def (a b : S) :
    GreenRTilde a b = (∀ e : S, IsIdempotentElem e → (e * a = a ↔ e * b = b)) := rfl

/-- Characterization of `PaperLib.Semigroup.GreenRTilde`. -/
@[grind =]
theorem greenRTilde_iff {a b : S} :
    GreenRTilde a b ↔ ∀ e : S, IsIdempotentElem e → (e * a = a ↔ e * b = b) := Iff.rfl

/-- Reflexivity of `PaperLib.Semigroup.GreenRTilde`. -/
@[refl]
theorem GreenRTilde.refl (a : S) : GreenRTilde a a := fun _ _ ↦ Iff.rfl

/-- Symmetry of `PaperLib.Semigroup.GreenRTilde`. -/
@[symm]
theorem GreenRTilde.symm {a b : S} (h : GreenRTilde a b) : GreenRTilde b a :=
  fun e he ↦ (h e he).symm

/-- Transitivity of `PaperLib.Semigroup.GreenRTilde`. -/
theorem GreenRTilde.trans {a b c : S} (hab : GreenRTilde a b) (hbc : GreenRTilde b c) :
    GreenRTilde a c :=
  fun e he ↦ (hab e he).trans (hbc e he)

/-- `PaperLib.Semigroup.GreenRTilde` is an equivalence relation on $S$. -/
theorem greenRTilde_equivalence : Equivalence (GreenRTilde (S := S)) := ⟨.refl, .symm, .trans⟩

/-- For $e \in E(S)$, $a \mathrel{\widetilde{\mathcal{R}}} e$ iff $e a = a$ and
$f a = a \implies f e = e$ for every $f \in E(S)$. -/
theorem greenRTilde_idempotent_iff {a e : S} (he : IsIdempotentElem e) :
    GreenRTilde a e ↔ e * a = a ∧ ∀ f : S, IsIdempotentElem f → f * a = a → f * e = e := by
  refine ⟨fun h ↦ ⟨(h e he).mpr he.eq, fun f hf hfa ↦ (h f hf).mp hfa⟩,
    fun ⟨hea, hmin⟩ f hf ↦ ⟨hmin f hf, fun hfe ↦ ?_⟩⟩
  calc f * a = f * (e * a) := by rw [hea]
    _ = (f * e) * a := (mul_assoc f e a).symm
    _ = a := by rw [hfe, hea]

/-- In a semigroup with commuting idempotents, each $\widetilde{\mathcal{R}}$-class contains at
most one idempotent. -/
theorem eq_of_greenRTilde_of_isIdempotentElem
    (hComm : ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e)
    {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (h : GreenRTilde e f) :
    e = f :=
  ((greenRTilde_idempotent_iff hf).mp h).1.symm.trans <|
    (hComm hf he).trans ((greenRTilde_idempotent_iff he).mp h.symm).1

/-- Green's starred right relation $\mathcal{R}^*$ is contained in $\widetilde{\mathcal{R}}$. -/
theorem GreenRStar.greenRTilde {a b : S} (h : GreenRStar a b) : GreenRTilde a b := fun e _ ↦ by
  simpa only [← WithOne.coe_mul, one_mul, WithOne.coe_inj] using
    greenRStar_iff.mp h (e : WithOne S) 1

/-- Green's right relation $\mathcal{R}$ is contained in $\widetilde{\mathcal{R}}$. -/
theorem GreenR.greenRTilde {a b : S} (h : GreenR a b) : GreenRTilde a b :=
  GreenRStar.greenRTilde h.greenRStar

/-- In any regular semigroup $S$, the extended relation $\widetilde{\mathcal{R}}$ coincides with
Green's relation $\mathcal{R}$. -/
theorem IsRegular.greenRTilde_iff_greenR (hS : IsRegular S) {a b : S} :
    GreenRTilde a b ↔ GreenR a b := by
  refine ⟨fun h ↦ ?_, GreenR.greenRTilde⟩
  have hle : ∀ {u v : S}, GreenRTilde u v → GreenRLE v u := fun {u v} huv ↦ by
    obtain ⟨u', hu'⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp
      (isRegular_iff.mp hS u)
    have he : IsIdempotentElem (u * u') := hu'.mul_right_idempotent
    have huu : (u * u') * u = u := (isSemigroupInverse_iff.mp hu').1
    have huv' : (u * u') * v = v := (huv (u * u') he).mp huu
    exact greenRLE_iff.mpr ⟨(u' * v : S), by rw [← WithOne.coe_mul, ← mul_assoc, huv']⟩
  exact greenR_iff.mpr ⟨hle h.symm, hle h⟩

/-- In any regular semigroup $S$, the relations $\widetilde{\mathcal{R}}$ and $\mathcal{R}^*$
coincide. -/
theorem IsRegular.greenRTilde_iff_greenRStar (hS : IsRegular S) {a b : S} :
    GreenRTilde a b ↔ GreenRStar a b :=
  (IsRegular.greenRTilde_iff_greenR hS).trans (hS.greenRStar_iff_greenR).symm

end GreenRTilde

/-- Setoid on $S$ induced by `PaperLib.Semigroup.GreenRTilde`. -/
@[expose] def greenRTildeSetoid (S : Type*) [Semigroup S] : Setoid S :=
  ⟨GreenRTilde, greenRTilde_equivalence⟩

private lemma map_isIdempotentElem_iff {S T : Type*} [Semigroup S] [Semigroup T] (φ : S ≃* T)
    {e : S} : IsIdempotentElem (φ e) ↔ IsIdempotentElem e := by
  change φ e * φ e = φ e ↔ e * e = e
  rw [← map_mul, φ.injective.eq_iff]

end Semigroup

namespace MulEquiv

open PaperLib.Semigroup

/-- Multiplicative equivalences preserve and reflect `PaperLib.Semigroup.GreenRTilde`. -/
@[grind =]
theorem greenRTilde_iff {S T : Type*} [Semigroup S] [Semigroup T] (φ : S ≃* T)
    {a b : S} : GreenRTilde (φ a) (φ b) ↔ GreenRTilde a b := by
  refine ⟨fun h e he ↦ ?_, fun h e' he' ↦ ?_⟩
  · have hφ := h (φ e) ((map_isIdempotentElem_iff φ).mpr he)
    simpa only [← map_mul, φ.injective.eq_iff] using hφ
  · have he : IsIdempotentElem (φ.symm e') :=
      (map_isIdempotentElem_iff φ.symm).mpr he'
    have hφ := h (φ.symm e') he
    simpa only [← φ.symm.injective.eq_iff, map_mul, _root_.MulEquiv.symm_apply_apply] using hφ

end MulEquiv

/-! ### 2. Weakly Left Adequate and Weakly Left Ample Semigroups -/

namespace Semigroup

/-- A semigroup $S$ is *weakly left adequate* if its idempotents commute and every
$\widetilde{\mathcal{R}}$-class contains an idempotent. -/
@[expose] def IsWeaklyLeftAdequate (S : Type*) [Semigroup S] : Prop :=
  (∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e) ∧
    (∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenRTilde a e)

/-- Definitional unfolding of `PaperLib.Semigroup.IsWeaklyLeftAdequate`. -/
lemma isWeaklyLeftAdequate_def (S : Type*) [Semigroup S] :
    IsWeaklyLeftAdequate S =
      ((∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e) ∧
        (∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenRTilde a e)) := rfl

/-- Characterization of `PaperLib.Semigroup.IsWeaklyLeftAdequate`. -/
@[grind =]
theorem isWeaklyLeftAdequate_iff {S : Type*} [Semigroup S] :
    IsWeaklyLeftAdequate S ↔
      (∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e) ∧
        (∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenRTilde a e) := Iff.rfl

namespace IsWeaklyLeftAdequate

section BasicAPI
variable {S : Type*} [Semigroup S]

/-- The canonical unary operation $a \mapsto a^+$ selecting the unique idempotent in the
$\widetilde{\mathcal{R}}$-class of $a$ in a weakly left adequate semigroup. -/
noncomputable def plus (hS : IsWeaklyLeftAdequate S) (a : S) : S := Classical.choose (hS.2 a)

/-- For every $a \in S$, $a^+$ is an idempotent of $S$. -/
theorem plus_isIdempotentElem (hS : IsWeaklyLeftAdequate S) (a : S) :
    IsIdempotentElem (hS.plus a) := (Classical.choose_spec (hS.2 a)).1

/-- For every $a \in S$, $a \mathrel{\widetilde{\mathcal{R}}} a^+$. -/
theorem plus_greenRTilde (hS : IsWeaklyLeftAdequate S) (a : S) : GreenRTilde a (hS.plus a) :=
  (Classical.choose_spec (hS.2 a)).2

/-- Uniqueness of $a^+$: any idempotent $\widetilde{\mathcal{R}}$-related to $a$ equals $a^+$. -/
theorem plus_unique (hS : IsWeaklyLeftAdequate S) {a e : S} (he : IsIdempotentElem e)
    (hae : GreenRTilde a e) : hS.plus a = e :=
  eq_of_greenRTilde_of_isIdempotentElem hS.1 (hS.plus_isIdempotentElem a) he
    ((hS.plus_greenRTilde a).symm.trans hae)

/-- Idempotents in a weakly left adequate semigroup commute. -/
theorem comm_of_isIdempotentElem (hS : IsWeaklyLeftAdequate S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : e * f = f * e := hS.1 he hf

/-- The product of two idempotents in a weakly left adequate semigroup is idempotent. -/
theorem mul_isIdempotentElem (hS : IsWeaklyLeftAdequate S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : IsIdempotentElem (e * f) := by
  change (e * f) * (e * f) = e * f
  calc (e * f) * (e * f) = e * (f * e) * f := by simp only [mul_assoc]
    _ = (e * e) * (f * f) := by rw [hS.1 hf he]; simp only [mul_assoc]
    _ = e * f := by rw [he.eq, hf.eq]

/-- In a weakly left adequate semigroup, $a^+ a = a$ for every $a \in S$. -/
@[simp, grind =]
theorem plus_mul_self (hS : IsWeaklyLeftAdequate S) (a : S) : hS.plus a * a = a :=
  ((greenRTilde_idempotent_iff (hS.plus_isIdempotentElem a)).mp (hS.plus_greenRTilde a)).1

/-- Every idempotent of a weakly left adequate semigroup is fixed by `plus`: $e^+ = e$. -/
theorem plus_of_isIdempotentElem (hS : IsWeaklyLeftAdequate S) {e : S} (he : IsIdempotentElem e) :
    hS.plus e = e := hS.plus_unique he (GreenRTilde.refl e)

/-- The unary operation `plus` is idempotent: $(a^+)^+ = a^+$. -/
@[simp, grind =]
theorem plus_plus (hS : IsWeaklyLeftAdequate S) (a : S) : hS.plus (hS.plus a) = hS.plus a :=
  hS.plus_of_isIdempotentElem (hS.plus_isIdempotentElem a)

/-- Any two `plus`-images commute: $a^+ b^+ = b^+ a^+$. -/
theorem plus_mul_plus_comm (hS : IsWeaklyLeftAdequate S) (a b : S) :
    hS.plus a * hS.plus b = hS.plus b * hS.plus a :=
  hS.1 (hS.plus_isIdempotentElem a) (hS.plus_isIdempotentElem b)

/-- Two elements are $\widetilde{\mathcal{R}}$-related iff their `plus`-images coincide. -/
theorem greenRTilde_iff_plus_eq (hS : IsWeaklyLeftAdequate S) {a b : S} :
    GreenRTilde a b ↔ hS.plus a = hS.plus b :=
  ⟨fun h ↦ hS.plus_unique (hS.plus_isIdempotentElem b) (h.trans (hS.plus_greenRTilde b)),
    fun h ↦ (hS.plus_greenRTilde a).trans (h ▸ (hS.plus_greenRTilde b).symm)⟩

/-- An idempotent $e \in E(S)$ fixes $a$ on the left iff it fixes $a^+$ on the left:
$e a = a \iff e a^+ = a^+$. -/
theorem isIdempotentElem_mul_self_iff_mul_plus (hS : IsWeaklyLeftAdequate S) {a e : S}
    (he : IsIdempotentElem e) : e * a = a ↔ e * hS.plus a = hS.plus a :=
  hS.plus_greenRTilde a e he

/-- Intersection of principal left ideals of `plus`-idempotents:
$S a^+ \cap S b^+ = S (a^+ b^+)$. -/
theorem leftIdeal_plus_inter (hS : IsWeaklyLeftAdequate S) (a b : S) :
    leftIdeal (hS.plus a) ∩ leftIdeal (hS.plus b) = leftIdeal (hS.plus a * hS.plus b) := by
  have ha := hS.plus_isIdempotentElem a; have hb := hS.plus_isIdempotentElem b
  ext x
  rw [Set.mem_inter_iff, mem_leftIdeal_iff_mul_eq_of_isIdempotentElem ha,
    mem_leftIdeal_iff_mul_eq_of_isIdempotentElem hb,
    mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.mul_isIdempotentElem ha hb)]
  refine ⟨fun ⟨hxa, hxb⟩ ↦ by rw [← mul_assoc, hxa, hxb], fun hxab ↦ ⟨?_, ?_⟩⟩
  · calc x * hS.plus a = x * (hS.plus a * hS.plus b) * hS.plus a := by rw [hxab]
      _ = x * (hS.plus b * (hS.plus a * hS.plus a)) := by
          rw [hS.plus_mul_plus_comm a b]; simp only [mul_assoc]
      _ = x := by rw [ha.eq, hS.plus_mul_plus_comm b a, hxab]
  · calc x * hS.plus b = x * (hS.plus a * hS.plus b) * hS.plus b := by rw [hxab]
      _ = x * (hS.plus a * (hS.plus b * hS.plus b)) := by simp only [mul_assoc]
      _ = x := by rw [hb.eq, hxab]

/-- In a weakly left adequate semigroup, $a \in S b$ iff $a \le_{\mathcal{L}} b$. -/
theorem mem_leftIdeal_iff_greenLLE (hS : IsWeaklyLeftAdequate S) {a b : S} :
    a ∈ leftIdeal b ↔ GreenLLE a b := by
  refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ greenLLE_mul_left s b, fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := greenLLE_iff.mp h
  cases u with
  | one =>
    exact ⟨hS.plus b, by rw [hS.plus_mul_self, WithOne.coe_inj.mp ((one_mul _).symm.trans hu)]⟩
  | coe s => exact ⟨s, (WithOne.coe_inj.mp ((WithOne.coe_mul s b).trans hu)).symm⟩

/-- In a weakly left adequate semigroup, $S a \subseteq S b \iff a \in S b$. -/
theorem leftIdeal_subset_leftIdeal_iff_mem (hS : IsWeaklyLeftAdequate S) {a b : S} :
    leftIdeal a ⊆ leftIdeal b ↔ a ∈ leftIdeal b :=
  ⟨fun h ↦ h ⟨hS.plus a, (hS.plus_mul_self a).symm⟩,
    fun h ↦ leftIdeal_subset_of_greenLLE (hS.mem_leftIdeal_iff_greenLLE.mp h)⟩

/-- In a weakly left adequate semigroup, $S a \subseteq S b \iff a \le_{\mathcal{L}} b$. -/
theorem leftIdeal_subset_leftIdeal_iff (hS : IsWeaklyLeftAdequate S) {a b : S} :
    leftIdeal a ⊆ leftIdeal b ↔ GreenLLE a b :=
  hS.leftIdeal_subset_leftIdeal_iff_mem.trans hS.mem_leftIdeal_iff_greenLLE

end BasicAPI

/-- On any commutative weakly left adequate semigroup, the left ample identity
$a e = (a e)^+ a$ holds automatically for all $a \in S$ and $e \in E(S)$. -/
theorem ample_left_of_commSemigroup {S : Type*} [CommSemigroup S]
    (hS : IsWeaklyLeftAdequate S) (a : S) {e : S} (he : IsIdempotentElem e) :
    a * e = hS.plus (a * e) * a := by
  have heae : e * (a * e) = a * e := by
    calc e * (a * e) = a * (e * e) := by rw [← mul_assoc, mul_comm e a, mul_assoc]
      _ = a * e := by rw [he.eq]
  have hef : e * hS.plus (a * e) = hS.plus (a * e) :=
    ((hS.plus_greenRTilde (a * e)) e he).mp heae
  calc a * e = hS.plus (a * e) * (a * e) := (hS.plus_mul_self (a * e)).symm
    _ = hS.plus (a * e) * (e * a) := congrArg (hS.plus (a * e) * ·) (mul_comm a e)
    _ = (e * hS.plus (a * e)) * a := by rw [← mul_assoc, mul_comm (hS.plus (a * e)) e]
    _ = hS.plus (a * e) * a := by rw [hef]

end IsWeaklyLeftAdequate

/-- A commutative semigroup is weakly left adequate if and only if every
$\widetilde{\mathcal{R}}$-class contains an idempotent. -/
theorem commSemigroup_isWeaklyLeftAdequate_iff {S : Type*} [CommSemigroup S] :
    IsWeaklyLeftAdequate S ↔ ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenRTilde a e :=
  ⟨fun hS ↦ hS.2, fun hex ↦ ⟨fun e f _ _ ↦ mul_comm e f, hex⟩⟩

end Semigroup

namespace MulEquiv

open PaperLib.Semigroup

private lemma isWeaklyLeftAdequate_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (hS : IsWeaklyLeftAdequate S) : IsWeaklyLeftAdequate T := by
  refine ⟨fun e' f' he' hf' ↦ ?_, fun b ↦ ?_⟩
  · have h := hS.1 ((map_isIdempotentElem_iff φ.symm).mpr he')
      ((map_isIdempotentElem_iff φ.symm).mpr hf')
    exact φ.symm.injective (by simpa only [map_mul] using h)
  · refine ⟨φ (hS.plus (φ.symm b)),
      (map_isIdempotentElem_iff φ).mpr (hS.plus_isIdempotentElem _), ?_⟩
    have hRT := hS.plus_greenRTilde (φ.symm b)
    simpa only [_root_.MulEquiv.apply_symm_apply] using (greenRTilde_iff φ).mpr hRT

/-- Semigroup isomorphisms preserve and reflect `PaperLib.Semigroup.IsWeaklyLeftAdequate`. -/
theorem isWeaklyLeftAdequate_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) : IsWeaklyLeftAdequate S ↔ IsWeaklyLeftAdequate T :=
  ⟨isWeaklyLeftAdequate_of_mulEquiv φ, isWeaklyLeftAdequate_of_mulEquiv φ.symm⟩

/-- Every semigroup isomorphism between weakly left adequate semigroups preserves `plus`. -/
theorem weaklyLeftAdequate_plus {S T : Type*} [Semigroup S] [Semigroup T]
    (hS : IsWeaklyLeftAdequate S) (hT : IsWeaklyLeftAdequate T) (φ : S ≃* T) (a : S) :
    φ (hS.plus a) = hT.plus (φ a) :=
  (hT.plus_unique ((map_isIdempotentElem_iff φ).mpr (hS.plus_isIdempotentElem a))
    ((greenRTilde_iff φ).mpr (hS.plus_greenRTilde a))).symm

end MulEquiv

namespace Semigroup

/-- A semigroup $S$ is *weakly left ample* (or *weakly left $E$-ample*) if its idempotents commute,
every $\widetilde{\mathcal{R}}$-class contains an idempotent, $\widetilde{\mathcal{R}}$ is a left
congruence, and the left ample law $a e = (a e)^+ a$ holds for all $a \in S$ and $e \in E(S)$. -/
@[expose] def IsWeaklyLeftAmple (S : Type*) [Semigroup S] : Prop :=
  (∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e) ∧
    (∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenRTilde a e) ∧
    (∀ ⦃c a b : S⦄, GreenRTilde a b → GreenRTilde (c * a) (c * b)) ∧
    (∀ a e : S, IsIdempotentElem e → ∀ f : S, IsIdempotentElem f →
      GreenRTilde (a * e) f → a * e = f * a)

/-- Definitional unfolding of `PaperLib.Semigroup.IsWeaklyLeftAmple`. -/
lemma isWeaklyLeftAmple_def (S : Type*) [Semigroup S] :
    IsWeaklyLeftAmple S =
      ((∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e) ∧
        (∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenRTilde a e) ∧
        (∀ ⦃c a b : S⦄, GreenRTilde a b → GreenRTilde (c * a) (c * b)) ∧
        (∀ a e : S, IsIdempotentElem e → ∀ f : S, IsIdempotentElem f →
          GreenRTilde (a * e) f → a * e = f * a)) := rfl

/-- Characterization of `PaperLib.Semigroup.IsWeaklyLeftAmple`. -/
@[grind =]
theorem isWeaklyLeftAmple_iff {S : Type*} [Semigroup S] :
    IsWeaklyLeftAmple S ↔
      (∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e) ∧
        (∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenRTilde a e) ∧
        (∀ ⦃c a b : S⦄, GreenRTilde a b → GreenRTilde (c * a) (c * b)) ∧
        (∀ a e : S, IsIdempotentElem e → ∀ f : S, IsIdempotentElem f →
          GreenRTilde (a * e) f → a * e = f * a) := Iff.rfl

namespace IsWeaklyLeftAmple

section BasicAPI
variable {S : Type*} [Semigroup S]

/-- Every weakly left ample semigroup is weakly left adequate. -/
theorem toIsWeaklyLeftAdequate (hS : IsWeaklyLeftAmple S) : IsWeaklyLeftAdequate S :=
  ⟨hS.1, hS.2.1⟩

/-- The canonical unary operation $a \mapsto a^+$ selecting the unique idempotent in the
$\widetilde{\mathcal{R}}$-class of $a$ in a weakly left ample semigroup. -/
noncomputable def plus (hS : IsWeaklyLeftAmple S) (a : S) : S :=
  hS.toIsWeaklyLeftAdequate.plus a

/-- For every $a \in S$, $a^+$ is an idempotent of $S$. -/
theorem plus_isIdempotentElem (hS : IsWeaklyLeftAmple S) (a : S) :
    IsIdempotentElem (hS.plus a) := hS.toIsWeaklyLeftAdequate.plus_isIdempotentElem a

/-- For every $a \in S$, $a \mathrel{\widetilde{\mathcal{R}}} a^+$. -/
theorem plus_greenRTilde (hS : IsWeaklyLeftAmple S) (a : S) : GreenRTilde a (hS.plus a) :=
  hS.toIsWeaklyLeftAdequate.plus_greenRTilde a

/-- Uniqueness of $a^+$: any idempotent $\widetilde{\mathcal{R}}$-related to $a$ equals $a^+$. -/
theorem plus_unique (hS : IsWeaklyLeftAmple S) {a e : S} (he : IsIdempotentElem e)
    (hae : GreenRTilde a e) : hS.plus a = e := hS.toIsWeaklyLeftAdequate.plus_unique he hae

/-- Idempotents in a weakly left ample semigroup commute. -/
theorem comm_of_isIdempotentElem (hS : IsWeaklyLeftAmple S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : e * f = f * e :=
  hS.toIsWeaklyLeftAdequate.comm_of_isIdempotentElem he hf

/-- The product of two idempotents in a weakly left ample semigroup is idempotent. -/
theorem mul_isIdempotentElem (hS : IsWeaklyLeftAmple S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : IsIdempotentElem (e * f) :=
  hS.toIsWeaklyLeftAdequate.mul_isIdempotentElem he hf

/-- In a weakly left ample semigroup, $a^+ a = a$ for every $a \in S$. -/
@[simp, grind =]
theorem plus_mul_self (hS : IsWeaklyLeftAmple S) (a : S) : hS.plus a * a = a :=
  hS.toIsWeaklyLeftAdequate.plus_mul_self a

/-- Every idempotent of a weakly left ample semigroup is fixed by `plus`: $e^+ = e$. -/
theorem plus_of_isIdempotentElem (hS : IsWeaklyLeftAmple S) {e : S} (he : IsIdempotentElem e) :
    hS.plus e = e := hS.toIsWeaklyLeftAdequate.plus_of_isIdempotentElem he

/-- The unary operation `plus` is idempotent: $(a^+)^+ = a^+$. -/
@[simp, grind =]
theorem plus_plus (hS : IsWeaklyLeftAmple S) (a : S) : hS.plus (hS.plus a) = hS.plus a :=
  hS.toIsWeaklyLeftAdequate.plus_plus a

/-- Any two `plus`-images commute: $a^+ b^+ = b^+ a^+$. -/
theorem plus_mul_plus_comm (hS : IsWeaklyLeftAmple S) (a b : S) :
    hS.plus a * hS.plus b = hS.plus b * hS.plus a :=
  hS.toIsWeaklyLeftAdequate.plus_mul_plus_comm a b

/-- In a weakly left ample semigroup, $\widetilde{\mathcal{R}}$ is a left congruence. -/
theorem greenRTilde_mul_left (hS : IsWeaklyLeftAmple S) {a b : S} (h : GreenRTilde a b) (c : S) :
    GreenRTilde (c * a) (c * b) := hS.2.2.1 h

/-- The left ample identity: $a e = (a e)^+ a$ for every $a \in S$ and $e \in E(S)$. -/
theorem ample_left (hS : IsWeaklyLeftAmple S) (a : S) {e : S} (he : IsIdempotentElem e) :
    a * e = hS.plus (a * e) * a :=
  hS.2.2.2 a e he (hS.plus (a * e)) (hS.plus_isIdempotentElem (a * e)) (hS.plus_greenRTilde (a * e))

/-- Left congruence identity for `plus`: $(a b)^+ = (a b^+)^+$. -/
theorem plus_mul_left (hS : IsWeaklyLeftAmple S) (a b : S) :
    hS.plus (a * b) = hS.plus (a * hS.plus b) :=
  hS.plus_unique (hS.plus_isIdempotentElem (a * hS.plus b))
    ((hS.greenRTilde_mul_left (hS.plus_greenRTilde b) a).trans
      (hS.plus_greenRTilde (a * hS.plus b)))

/-- Projection multiplication identity (LR3): $(a^+ b)^+ = a^+ b^+$. -/
theorem plus_mul_eq_mul_plus (hS : IsWeaklyLeftAmple S) (a b : S) :
    hS.plus (hS.plus a * b) = hS.plus a * hS.plus b :=
  hS.plus_unique
    (hS.mul_isIdempotentElem (hS.plus_isIdempotentElem a) (hS.plus_isIdempotentElem b))
    (hS.greenRTilde_mul_left (hS.plus_greenRTilde b) (hS.plus a))

/-- Right-projection identity (LR4): $a b^+ = (a b)^+ a$. -/
theorem mul_plus_eq_plus_mul_self (hS : IsWeaklyLeftAmple S) (a b : S) :
    a * hS.plus b = hS.plus (a * b) * a := by
  rw [hS.ample_left a (hS.plus_isIdempotentElem b), ← hS.plus_mul_left a b]

/-- Two elements are $\widetilde{\mathcal{R}}$-related iff their `plus`-images coincide. -/
theorem greenRTilde_iff_plus_eq (hS : IsWeaklyLeftAmple S) {a b : S} :
    GreenRTilde a b ↔ hS.plus a = hS.plus b :=
  hS.toIsWeaklyLeftAdequate.greenRTilde_iff_plus_eq

/-- An idempotent $e \in E(S)$ fixes $a$ on the left iff it fixes $a^+$ on the left:
$e a = a \iff e a^+ = a^+$. -/
theorem isIdempotentElem_mul_self_iff_mul_plus (hS : IsWeaklyLeftAmple S) {a e : S}
    (he : IsIdempotentElem e) : e * a = a ↔ e * hS.plus a = hS.plus a :=
  hS.toIsWeaklyLeftAdequate.isIdempotentElem_mul_self_iff_mul_plus he

/-- Intersection of principal left ideals of `plus`-idempotents:
$S a^+ \cap S b^+ = S (a^+ b^+)$. -/
theorem leftIdeal_plus_inter (hS : IsWeaklyLeftAmple S) (a b : S) :
    leftIdeal (hS.plus a) ∩ leftIdeal (hS.plus b) = leftIdeal (hS.plus a * hS.plus b) :=
  hS.toIsWeaklyLeftAdequate.leftIdeal_plus_inter a b

/-- In a weakly left ample semigroup, $a \in S b$ iff $a \le_{\mathcal{L}} b$. -/
theorem mem_leftIdeal_iff_greenLLE (hS : IsWeaklyLeftAmple S) {a b : S} :
    a ∈ leftIdeal b ↔ GreenLLE a b := hS.toIsWeaklyLeftAdequate.mem_leftIdeal_iff_greenLLE

/-- In a weakly left ample semigroup, $S a \subseteq S b \iff a \in S b$. -/
theorem leftIdeal_subset_leftIdeal_iff_mem (hS : IsWeaklyLeftAmple S) {a b : S} :
    leftIdeal a ⊆ leftIdeal b ↔ a ∈ leftIdeal b :=
  hS.toIsWeaklyLeftAdequate.leftIdeal_subset_leftIdeal_iff_mem

/-- In a weakly left ample semigroup, $S a \subseteq S b \iff a \le_{\mathcal{L}} b$. -/
theorem leftIdeal_subset_leftIdeal_iff (hS : IsWeaklyLeftAmple S) {a b : S} :
    leftIdeal a ⊆ leftIdeal b ↔ GreenLLE a b :=
  hS.toIsWeaklyLeftAdequate.leftIdeal_subset_leftIdeal_iff

end BasicAPI

end IsWeaklyLeftAmple

end Semigroup

namespace MulEquiv

open PaperLib.Semigroup

private lemma isWeaklyLeftAmple_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (hS : IsWeaklyLeftAmple S) : IsWeaklyLeftAmple T := by
  refine ⟨fun e' f' he' hf' ↦ ?_, fun b ↦ ?_, fun c' a' b' hab' ↦ ?_,
    fun b e' he' f' hf' hRT ↦ ?_⟩
  · have h := hS.1 ((map_isIdempotentElem_iff φ.symm).mpr he')
      ((map_isIdempotentElem_iff φ.symm).mpr hf')
    exact φ.symm.injective (by simpa only [map_mul] using h)
  · refine ⟨φ (hS.plus (φ.symm b)),
      (map_isIdempotentElem_iff φ).mpr (hS.plus_isIdempotentElem _), ?_⟩
    have hRT := hS.plus_greenRTilde (φ.symm b)
    simpa only [_root_.MulEquiv.apply_symm_apply] using (greenRTilde_iff φ).mpr hRT
  · have hRT : GreenRTilde (φ.symm c' * φ.symm a') (φ.symm c' * φ.symm b') :=
      hS.2.2.1 ((greenRTilde_iff φ.symm).mpr hab')
    rw [← map_mul, ← map_mul] at hRT
    exact (greenRTilde_iff φ.symm).mp hRT
  · have he : IsIdempotentElem (φ.symm e') := (map_isIdempotentElem_iff φ.symm).mpr he'
    have hf : IsIdempotentElem (φ.symm f') := (map_isIdempotentElem_iff φ.symm).mpr hf'
    have hRT' : GreenRTilde (φ.symm b * φ.symm e') (φ.symm f') := by
      rw [← map_mul]; exact (greenRTilde_iff φ.symm).mpr hRT
    have hamp := hS.2.2.2 (φ.symm b) (φ.symm e') he (φ.symm f') hf hRT'
    exact φ.symm.injective (by simpa only [map_mul] using hamp)

/-- Semigroup isomorphisms preserve and reflect `PaperLib.Semigroup.IsWeaklyLeftAmple`. -/
theorem isWeaklyLeftAmple_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) : IsWeaklyLeftAmple S ↔ IsWeaklyLeftAmple T :=
  ⟨isWeaklyLeftAmple_of_mulEquiv φ, isWeaklyLeftAmple_of_mulEquiv φ.symm⟩

/-- Every semigroup isomorphism between weakly left ample semigroups preserves `plus`. -/
theorem weaklyLeftAmple_plus {S T : Type*} [Semigroup S] [Semigroup T]
    (hS : IsWeaklyLeftAmple S) (hT : IsWeaklyLeftAmple T) (φ : S ≃* T) (a : S) :
    φ (hS.plus a) = hT.plus (φ a) :=
  (hT.plus_unique ((map_isIdempotentElem_iff φ).mpr (hS.plus_isIdempotentElem a))
    ((greenRTilde_iff φ).mpr (hS.plus_greenRTilde a))).symm

end MulEquiv

namespace Semigroup

section CommAndFinite
variable {S : Type*} [CommSemigroup S]

/-- **Commutative characterization of weakly left ample semigroups**: a commutative semigroup $S$
is weakly left ample iff every $\widetilde{\mathcal{R}}$-class contains an idempotent and
$\widetilde{\mathcal{R}}$ is a left congruence on $S$ (the left ample law $a e = (a e)^+ a$ holds
automatically from commutativity). -/
theorem commSemigroup_isWeaklyLeftAmple_iff :
    IsWeaklyLeftAmple S ↔
      (∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenRTilde a e) ∧
        (∀ ⦃c a b : S⦄, GreenRTilde a b → GreenRTilde (c * a) (c * b)) := by
  refine ⟨fun hS ↦ ⟨hS.2.1, hS.2.2.1⟩, fun ⟨hex, hlcong⟩ ↦ ?_⟩
  have hAdeq : IsWeaklyLeftAdequate S := commSemigroup_isWeaklyLeftAdequate_iff.mpr hex
  refine ⟨fun e f _ _ ↦ mul_comm e f, hex, hlcong, fun a e he f hf hRT ↦ ?_⟩
  rw [hAdeq.ample_left_of_commSemigroup a he, hAdeq.plus_unique hf hRT]

/-- On any commutative weakly left ample semigroup, `plus` is multiplicative:
$(a b)^+ = a^+ b^+$. -/
theorem IsWeaklyLeftAmple.plus_mul_of_commSemigroup (hS : IsWeaklyLeftAmple S) (a b : S) :
    hS.plus (a * b) = hS.plus a * hS.plus b := by
  rw [hS.plus_mul_left, mul_comm a (hS.plus b), hS.plus_mul_eq_mul_plus,
    mul_comm (hS.plus b) (hS.plus a)]

private lemma plus_ppow_of_commSemigroup (hS : IsWeaklyLeftAmple S) (a : S) (m : ℕ+) :
    hS.plus (ppow a m) = hS.plus a := by
  induction m using PNat.recOn with
  | one => rw [ppow_one]
  | succ k ih =>
    rw [ppow_succ, hS.plus_mul_of_commSemigroup, ih, (hS.plus_isIdempotentElem a).eq]

/-- On any commutative weakly left ample semigroup, any idempotent positive power $a^n$
equals $a^+$. -/
theorem IsWeaklyLeftAmple.ppow_eq_plus_of_isIdempotentElem_of_commSemigroup
    (hS : IsWeaklyLeftAmple S) {a : S} {n : ℕ+} (hn : IsIdempotentElem (ppow a n)) :
    ppow a n = hS.plus a := by
  rw [← hS.plus_of_isIdempotentElem hn, plus_ppow_of_commSemigroup hS a n]

/-- Every finite commutative weakly left ample semigroup is regular. -/
theorem isRegular_of_commSemigroup_of_isWeaklyLeftAmple_of_finite [Finite S]
    (hS : IsWeaklyLeftAmple S) : IsRegular S := by
  rw [_root_.Semigroup.isRegular_iff]
  intro a
  obtain ⟨n, hn⟩ := (IsPeriodic.of_finite S).exists_isIdempotentElem_ppow a
  have hpn : ppow a n = hS.plus a :=
    hS.ppow_eq_plus_of_isIdempotentElem_of_commSemigroup hn
  rw [isVonNeumannRegularElem_iff]
  induction n using PNat.recOn with
  | one =>
    rw [ppow_one] at hn
    exact ⟨a, isInnerInverse_iff.mpr (by rw [hn.eq, hn.eq])⟩
  | succ k _ =>
    refine ⟨ppow a k, isInnerInverse_iff.mpr ?_⟩
    rw [mul_comm a (ppow a k), ← ppow_succ, hpn, hS.plus_mul_self]

/-- Every finite commutative weakly left ample semigroup is left ample. -/
theorem isLeftAmple_of_commSemigroup_of_isWeaklyLeftAmple_of_finite [Finite S]
    (hS : IsWeaklyLeftAmple S) : IsLeftAmple S := by
  have hReg := isRegular_of_commSemigroup_of_isWeaklyLeftAmple_of_finite hS
  refine ⟨hS.1, fun a ↦ ⟨hS.plus a, hS.plus_isIdempotentElem a, ?_⟩,
    fun a e he f hf hRS ↦ hS.2.2.2 a e he f hf (GreenRStar.greenRTilde hRS)⟩
  exact (IsRegular.greenRTilde_iff_greenRStar hReg).mp (hS.plus_greenRTilde a)

end CommAndFinite

/-! ### 3. Left Restriction $(2, 1)$-Algebras, $E(S)$-Fullness, and Left Ample Bridges -/

/-- Gould's four equational axioms for a $(2, 1)$-algebra $(S, \cdot, u)$ to be a *left restriction
semigroup*: $u(a) a = a$, $u(a) u(b) = u(b) u(a)$, $u(u(a) b) = u(a) u(b)$, and
$a u(b) = u(a b) a$. -/
@[expose] def IsLeftRestrictionUnaryOp (S : Type*) [Semigroup S] (u : S → S) : Prop :=
  (∀ a : S, u a * a = a) ∧ (∀ a b : S, u a * u b = u b * u a) ∧
    (∀ a b : S, u (u a * b) = u a * u b) ∧ (∀ a b : S, a * u b = u (a * b) * a)

/-- Definitional unfolding of `PaperLib.Semigroup.IsLeftRestrictionUnaryOp`. -/
lemma isLeftRestrictionUnaryOp_def (S : Type*) [Semigroup S] (u : S → S) :
    IsLeftRestrictionUnaryOp S u =
      ((∀ a : S, u a * a = a) ∧ (∀ a b : S, u a * u b = u b * u a) ∧
        (∀ a b : S, u (u a * b) = u a * u b) ∧ (∀ a b : S, a * u b = u (a * b) * a)) := rfl

/-- An *$E(S)$-full left restriction unary operation* on a semigroup $S$ is a left restriction
unary operation $u : S \to S$ fixing every idempotent of $S$: $u(e) = e$ for all $e \in E(S)$. -/
@[expose] def IsFullLeftRestrictionUnaryOp (S : Type*) [Semigroup S] (u : S → S) : Prop :=
  IsLeftRestrictionUnaryOp S u ∧ ∀ e : S, IsIdempotentElem e → u e = e

/-- Definitional unfolding of `PaperLib.Semigroup.IsFullLeftRestrictionUnaryOp`. -/
lemma isFullLeftRestrictionUnaryOp_def (S : Type*) [Semigroup S] (u : S → S) :
    IsFullLeftRestrictionUnaryOp S u =
      (IsLeftRestrictionUnaryOp S u ∧ ∀ e : S, IsIdempotentElem e → u e = e) := rfl

section LeftRestrictionVariety
variable {S : Type*} [Semigroup S]

/-- Characterization of `PaperLib.Semigroup.IsLeftRestrictionUnaryOp`. -/
@[grind =]
theorem isLeftRestrictionUnaryOp_iff {u : S → S} :
    IsLeftRestrictionUnaryOp S u ↔
      (∀ a : S, u a * a = a) ∧ (∀ a b : S, u a * u b = u b * u a) ∧
        (∀ a b : S, u (u a * b) = u a * u b) ∧ (∀ a b : S, a * u b = u (a * b) * a) := Iff.rfl

/-- Characterization of `PaperLib.Semigroup.IsFullLeftRestrictionUnaryOp`. -/
@[grind =]
theorem isFullLeftRestrictionUnaryOp_iff {u : S → S} :
    IsFullLeftRestrictionUnaryOp S u ↔
      IsLeftRestrictionUnaryOp S u ∧ ∀ e : S, IsIdempotentElem e → u e = e := Iff.rfl

/-- Every image $u(a)$ of a left restriction unary operation is an idempotent of $S$. -/
theorem IsLeftRestrictionUnaryOp.isIdempotentElem {u : S → S} (hu : IsLeftRestrictionUnaryOp S u)
    (a : S) : IsIdempotentElem (u a) := by
  change u a * u a = u a
  rw [← hu.2.2.1 a a, hu.1 a]

/-- Every left restriction unary operation is unary-idempotent: $u(u(a)) = u(a)$. -/
theorem IsLeftRestrictionUnaryOp.apply_apply {u : S → S} (hu : IsLeftRestrictionUnaryOp S u)
    (a : S) : u (u a) = u a := by
  calc u (u a) = u (u a * u a) := by rw [(hu.isIdempotentElem a).eq]
    _ = u a * u (u a) := hu.2.2.1 a (u a)
    _ = u (u a) * u a := hu.2.1 a (u a)
    _ = u a := hu.1 (u a)

/-- Projection-product invariance of a left restriction unary operation:
$u(u(a) u(b)) = u(a) u(b)$. -/
theorem IsLeftRestrictionUnaryOp.apply_mul_apply {u : S → S} (hu : IsLeftRestrictionUnaryOp S u)
    (a b : S) : u (u a * u b) = u a * u b := by
  rw [hu.2.2.1 a (u b), hu.apply_apply b]

/-- Left congruence identity for a left restriction unary operation:
$u(a b) = u(a u(b))$. -/
theorem IsLeftRestrictionUnaryOp.apply_mul_left {u : S → S} (hu : IsLeftRestrictionUnaryOp S u)
    (a b : S) : u (a * b) = u (a * u b) := by
  calc u (a * b) = u (u a * (a * b)) := by rw [← mul_assoc, hu.1 a]
    _ = u a * u (a * b) := hu.2.2.1 a (a * b)
    _ = u (a * b) * u a := hu.2.1 a (a * b)
    _ = u (u (a * b) * a) := (hu.2.2.1 (a * b) a).symm
    _ = u (a * u b) := by rw [← hu.2.2.2 a b]

/-- Derived identity $a u(b) = u(a u(b)) a$ of a left restriction unary operation. -/
theorem IsLeftRestrictionUnaryOp.mul_apply_eq_apply_mul_apply {u : S → S}
    (hu : IsLeftRestrictionUnaryOp S u) (a b : S) : a * u b = u (a * u b) * a := by
  rw [← hu.apply_mul_left a b]
  exact hu.2.2.2 a b

/-- Restriction of a left restriction unary operation to a $u$-closed subsemigroup. -/
theorem isLeftRestrictionUnaryOp_subsemigroup {u : S → S} (hu : IsLeftRestrictionUnaryOp S u)
    (T : Subsemigroup S) (hT : ∀ a ∈ T, u a ∈ T) :
    IsLeftRestrictionUnaryOp T (fun x : T ↦ ⟨u x.1, hT x.1 x.2⟩) :=
  ⟨fun a ↦ Subtype.ext (hu.1 a.1), fun a b ↦ Subtype.ext (hu.2.1 a.1 b.1),
    fun a b ↦ Subtype.ext (hu.2.2.1 a.1 b.1), fun a b ↦ Subtype.ext (hu.2.2.2 a.1 b.1)⟩

/-- Restriction of an $E(S)$-full left restriction unary operation to a $u$-closed subsemigroup is
$E(T)$-full. -/
theorem isFullLeftRestrictionUnaryOp_subsemigroup {u : S → S}
    (hu : IsFullLeftRestrictionUnaryOp S u) (T : Subsemigroup S) (hT : ∀ a ∈ T, u a ∈ T) :
    IsFullLeftRestrictionUnaryOp T (fun x : T ↦ ⟨u x.1, hT x.1 x.2⟩) :=
  ⟨isLeftRestrictionUnaryOp_subsemigroup hu.1 T hT,
    fun e he ↦ Subtype.ext (hu.2 e.1 (congrArg Subtype.val he))⟩

/-- Every $E(S)$-full left restriction unary operation satisfies
$a \mathrel{\widetilde{\mathcal{R}}} u(a)$ for all $a \in S$. -/
theorem IsFullLeftRestrictionUnaryOp.greenRTilde {u : S → S}
    (hu : IsFullLeftRestrictionUnaryOp S u) (a : S) : GreenRTilde a (u a) := by
  rw [greenRTilde_idempotent_iff (hu.1.isIdempotentElem a)]
  refine ⟨hu.1.1 a, fun f hf hfa ↦ ?_⟩
  calc f * u a = u f * u a := by rw [hu.2 f hf]
    _ = u (u f * a) := (hu.1.2.2.1 f a).symm
    _ = u (f * a) := by rw [hu.2 f hf]
    _ = u a := by rw [hfa]

/-- Every $E(S)$-full left restriction unary operation witnesses `IsWeaklyLeftAmple S`. -/
theorem IsFullLeftRestrictionUnaryOp.isWeaklyLeftAmple {u : S → S}
    (hu : IsFullLeftRestrictionUnaryOp S u) : IsWeaklyLeftAmple S := by
  have hcomm : ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e :=
    fun e f he hf ↦ by rw [← hu.2 e he, ← hu.2 f hf]; exact hu.1.2.1 e f
  refine ⟨hcomm, fun a ↦ ⟨u a, hu.1.isIdempotentElem a, hu.greenRTilde a⟩, fun c a b hab ↦ ?_,
    fun a e he f hf hRT ↦ ?_⟩
  · have hua : u a = u b := eq_of_greenRTilde_of_isIdempotentElem hcomm
      (hu.1.isIdempotentElem a) (hu.1.isIdempotentElem b)
      ((hu.greenRTilde a).symm.trans (hab.trans (hu.greenRTilde b)))
    have huc : u (c * a) = u (c * b) := by
      rw [hu.1.apply_mul_left c a, hua, ← hu.1.apply_mul_left c b]
    exact (hu.greenRTilde (c * a)).trans (huc ▸ (hu.greenRTilde (c * b)).symm)
  · have hfu : f = u (a * e) :=
      eq_of_greenRTilde_of_isIdempotentElem hcomm hf (hu.1.isIdempotentElem (a * e))
        (hRT.symm.trans (hu.greenRTilde (a * e)))
    rw [hfu, ← hu.1.2.2.2 a e, hu.2 e he]

/-- The canonical `plus` operation induced by an $E(S)$-full left restriction unary operation $u$
coincides with $u$. -/
theorem IsFullLeftRestrictionUnaryOp.plus_eq {u : S → S} (hu : IsFullLeftRestrictionUnaryOp S u)
    (a : S) : hu.isWeaklyLeftAmple.plus a = u a :=
  hu.isWeaklyLeftAmple.plus_unique (hu.1.isIdempotentElem a) (hu.greenRTilde a)

/-- On a weakly left ample semigroup $S$, the canonical unary operation `hS.plus` is an
$E(S)$-full left restriction unary operation. -/
theorem IsWeaklyLeftAmple.isFullLeftRestrictionUnaryOp_plus (hS : IsWeaklyLeftAmple S) :
    IsFullLeftRestrictionUnaryOp S hS.plus :=
  ⟨⟨hS.plus_mul_self, hS.plus_mul_plus_comm, hS.plus_mul_eq_mul_plus,
    hS.mul_plus_eq_plus_mul_self⟩,
    fun _ he ↦ hS.plus_of_isIdempotentElem he⟩

/-- On a weakly left ample semigroup $S$, every $E(S)$-full left restriction unary operation $u$
coincides with `hS.plus`. -/
theorem IsWeaklyLeftAmple.eq_plus_of_isFullLeftRestrictionUnaryOp (hS : IsWeaklyLeftAmple S)
    {u : S → S} (hu : IsFullLeftRestrictionUnaryOp S u) (a : S) : u a = hS.plus a :=
  (hS.plus_unique (hu.1.isIdempotentElem a) (hu.greenRTilde a)).symm

/-- A semigroup $S$ is weakly left ample iff it admits an $E(S)$-full left restriction unary
operation. -/
theorem isWeaklyLeftAmple_iff_exists_isFullLeftRestrictionUnaryOp :
    IsWeaklyLeftAmple S ↔ ∃ u : S → S, IsFullLeftRestrictionUnaryOp S u :=
  ⟨fun hS ↦ ⟨hS.plus, hS.isFullLeftRestrictionUnaryOp_plus⟩,
    fun ⟨_, hu⟩ ↦ hu.isWeaklyLeftAmple⟩

/-- Any `plus`-closed subsemigroup of a weakly left ample semigroup is weakly left ample. -/
theorem isWeaklyLeftAmple_subsemigroup_of_plus_mem (hS : IsWeaklyLeftAmple S)
    (T : Subsemigroup S) (hT : ∀ a ∈ T, hS.plus a ∈ T) : IsWeaklyLeftAmple T :=
  (isFullLeftRestrictionUnaryOp_subsemigroup
    hS.isFullLeftRestrictionUnaryOp_plus T hT).isWeaklyLeftAmple

/-- On a weakly left adequate semigroup $S$, `hS.plus` is an $E(S)$-full left restriction unary
operation iff it is a left restriction unary operation. -/
theorem IsWeaklyLeftAdequate.isFullLeftRestrictionUnaryOp_plus_iff
    (hS : IsWeaklyLeftAdequate S) :
    IsFullLeftRestrictionUnaryOp S hS.plus ↔ IsLeftRestrictionUnaryOp S hS.plus :=
  ⟨And.left, fun hu ↦ ⟨hu, fun _ he ↦ hS.plus_of_isIdempotentElem he⟩⟩

/-- Four-way equivalence for a weakly left adequate semigroup $S$: `hS.plus` is an $E(S)$-full
left restriction unary operation iff it is a left restriction unary operation iff $S$ is weakly
left ample iff $\widetilde{\mathcal{R}}$ is a left congruence and the left ample law holds. -/
theorem IsWeaklyLeftAdequate.isFullLeftRestrictionUnaryOp_plus_tfae
    (hS : IsWeaklyLeftAdequate S) :
    List.TFAE
      [IsFullLeftRestrictionUnaryOp S hS.plus,
        IsLeftRestrictionUnaryOp S hS.plus,
        IsWeaklyLeftAmple S,
        (∀ ⦃c a b : S⦄, GreenRTilde a b → GreenRTilde (c * a) (c * b)) ∧
          (∀ a e : S, IsIdempotentElem e → a * e = hS.plus (a * e) * a)] := by
  tfae_have 1 → 2 := And.left
  tfae_have 2 → 1 := fun hu ↦ ⟨hu, fun _ he ↦ hS.plus_of_isIdempotentElem he⟩
  tfae_have 1 → 3 := fun hu ↦ hu.isWeaklyLeftAmple
  tfae_have 3 → 4 := fun hWLA ↦ ⟨hWLA.2.2.1, fun a e he ↦ by
    simpa only [show hWLA.plus (a * e) = hS.plus (a * e) from rfl] using hWLA.ample_left a he⟩
  tfae_have 4 → 3 := fun ⟨hlc, hamp⟩ ↦ ⟨hS.1, hS.2, hlc, fun a e he f hf hRT ↦ by
    rw [hamp a e he, hS.plus_unique hf hRT]⟩
  tfae_have 3 → 1 := fun hWLA ↦ by
    simpa only [show hWLA.plus = hS.plus from rfl] using hWLA.isFullLeftRestrictionUnaryOp_plus
  tfae_finish

/-- On a weakly left adequate semigroup $S$, `hS.plus` satisfies Gould's projection identity (LR3)
$(a^+ b)^+ = a^+ b^+$ iff $\widetilde{\mathcal{R}}$ is preserved under left multiplication by
idempotents. -/
theorem IsWeaklyLeftAdequate.plus_mul_eq_mul_plus_iff_idem_mul
    (hS : IsWeaklyLeftAdequate S) :
    (∀ a b : S, hS.plus (hS.plus a * b) = hS.plus a * hS.plus b) ↔
      ∀ ⦃e a b : S⦄, IsIdempotentElem e → GreenRTilde a b → GreenRTilde (e * a) (e * b) := by
  refine ⟨fun hmul e a b he hab ↦ ?_, fun hidem a b ↦ ?_⟩
  · rw [hS.greenRTilde_iff_plus_eq, ← hS.plus_of_isIdempotentElem he,
      hmul e a, hmul e b, hS.greenRTilde_iff_plus_eq.mp hab]
  · have ha := hS.plus_isIdempotentElem a; have hb := hS.plus_isIdempotentElem b
    exact hS.plus_unique (hS.mul_isIdempotentElem ha hb) (hidem ha (hS.plus_greenRTilde b))

/-- On any left ample semigroup $S$, the canonical unary operation `hS.plus` is an $E(S)$-full left
restriction unary operation. -/
theorem IsLeftAmple.isFullLeftRestrictionUnaryOp_plus (hS : IsLeftAmple S) :
    IsFullLeftRestrictionUnaryOp S hS.plus := by
  refine ⟨⟨hS.plus_mul_self, hS.plus_mul_plus_comm, fun a b ↦ ?_, fun a b ↦ ?_⟩,
    fun _ he ↦ hS.plus_of_isIdempotentElem he⟩
  · rw [hS.plus_mul_left (hS.plus a) b]
    exact hS.plus_of_isIdempotentElem
      (hS.mul_isIdempotentElem (hS.plus_isIdempotentElem a) (hS.plus_isIdempotentElem b))
  · rw [hS.ample_left a (hS.plus_isIdempotentElem b), ← hS.plus_mul_left a b]

/-- Every left ample semigroup is weakly left ample. -/
theorem IsLeftAmple.isWeaklyLeftAmple (hS : IsLeftAmple S) : IsWeaklyLeftAmple S :=
  (IsLeftAmple.isFullLeftRestrictionUnaryOp_plus hS).isWeaklyLeftAmple

/-- On any left ample semigroup $S$, the canonical weakly left ample unary operation coincides with
`IsLeftAmple.plus`. -/
@[grind =]
theorem IsLeftAmple.isWeaklyLeftAmple_plus_eq (hS : IsLeftAmple S) (a : S) :
    (IsLeftAmple.isWeaklyLeftAmple hS).plus a = hS.plus a :=
  (IsLeftAmple.isFullLeftRestrictionUnaryOp_plus hS).plus_eq a

end LeftRestrictionVariety

/-- Arbitrary direct products of left restriction $(2, 1)$-algebras are left restriction
$(2, 1)$-algebras. -/
theorem isLeftRestrictionUnaryOp_pi {ι : Type*} {F : ι → Type*} [∀ i, Semigroup (F i)]
    {u : ∀ i, F i → F i} (hu : ∀ i, IsLeftRestrictionUnaryOp (F i) (u i)) :
    IsLeftRestrictionUnaryOp (∀ i, F i) (fun f i ↦ u i (f i)) :=
  ⟨fun a ↦ funext fun i ↦ (hu i).1 (a i), fun a b ↦ funext fun i ↦ (hu i).2.1 (a i) (b i),
    fun a b ↦ funext fun i ↦ (hu i).2.2.1 (a i) (b i),
    fun a b ↦ funext fun i ↦ (hu i).2.2.2 (a i) (b i)⟩

/-- Arbitrary direct products of $E(S_i)$-full left restriction unary operations are full on the
product semigroup. -/
theorem isFullLeftRestrictionUnaryOp_pi {ι : Type*} {F : ι → Type*} [∀ i, Semigroup (F i)]
    {u : ∀ i, F i → F i} (hu : ∀ i, IsFullLeftRestrictionUnaryOp (F i) (u i)) :
    IsFullLeftRestrictionUnaryOp (∀ i, F i) (fun f i ↦ u i (f i)) :=
  ⟨isLeftRestrictionUnaryOp_pi fun i ↦ (hu i).1,
    fun e he ↦ funext fun i ↦ (hu i).2 (e i) (congrFun he i)⟩

/-- Arbitrary direct products of weakly left ample semigroups are weakly left ample. -/
theorem isWeaklyLeftAmple_pi {ι : Type*} {F : ι → Type*} [∀ i, Semigroup (F i)]
    (hF : ∀ i, IsWeaklyLeftAmple (F i)) : IsWeaklyLeftAmple (∀ i, F i) :=
  (isFullLeftRestrictionUnaryOp_pi
    fun i ↦ (hF i).isFullLeftRestrictionUnaryOp_plus).isWeaklyLeftAmple

end Semigroup

namespace InverseSemigroup

/-- Every inverse semigroup is weakly left ample. -/
theorem isWeaklyLeftAmple (Q : Type*) [_root_.InverseSemigroup Q] :
    PaperLib.Semigroup.IsWeaklyLeftAmple Q :=
  PaperLib.Semigroup.IsLeftAmple.isWeaklyLeftAmple (_root_.InverseSemigroup.isLeftAmple Q)

/-- In an inverse semigroup $Q$, the canonical weakly left ample unary operation is
$a^+ = a a^*$. -/
@[simp, grind =]
theorem isWeaklyLeftAmple_plus_eq_mul_star {Q : Type*} [_root_.InverseSemigroup Q] (a : Q) :
    (isWeaklyLeftAmple Q).plus a = a * star a :=
  (PaperLib.Semigroup.IsLeftAmple.isWeaklyLeftAmple_plus_eq
    (_root_.InverseSemigroup.isLeftAmple Q) a).trans
    (_root_.InverseSemigroup.plus_eq_mul_star a)

end InverseSemigroup

/-! ### 4. Concrete Separating Counterexamples -/

namespace Semigroup

section SeparatingCounterexamples

universe u

private lemma isLeftAmple_down {S : Type*} [Semigroup S]
    (hLA : IsLeftAmple (ULift.{u} S)) : IsLeftAmple S := by
  let φ : S ≃* ULift.{u} S := _root_.MulEquiv.ulift.symm
  refine ⟨fun e f he hf ↦ ?_, fun x ↦ ?_, fun x e he f hf hRS ↦ ?_⟩
  · exact φ.injective (by
      rw [map_mul, map_mul]
      exact hLA.1 ((map_isIdempotentElem_iff φ).mpr he) ((map_isIdempotentElem_iff φ).mpr hf))
  · refine ⟨(hLA.plus (φ x)).down, ?_, φ.greenRStar_iff.mp (hLA.plus_greenRStar (φ x))⟩
    exact congrArg ULift.down (hLA.plus_isIdempotentElem (φ x)).eq
  · have hamp := hLA.2.2 (φ x) (φ e) ((map_isIdempotentElem_iff φ).mpr he)
      (φ f) ((map_isIdempotentElem_iff φ).mpr hf) (by
        change GreenRStar (φ (x * e)) (φ f)
        exact φ.greenRStar_iff.mpr hRS)
    exact φ.injective (by rw [map_mul, map_mul]; exact hamp)

private abbrev NullExtMonoid : Type := WithOne (FinMonogenic 2 1)

private def nullGen : FinMonogenic 2 1 := FinMonogenic.gen
private def nullZero : FinMonogenic 2 1 := nullGen * nullGen

private lemma finMonogenic_two_one_eq (u : FinMonogenic 2 1) :
    u = nullGen ∨ u = nullZero := by revert u; decide

private lemma finMonogenic_two_one_mul (u v : FinMonogenic 2 1) :
    u * v = nullZero := by revert u v; decide

private lemma nullGen_ne_nullZero : nullGen ≠ nullZero := by decide

private def m3Zero : NullExtMonoid := (nullZero : NullExtMonoid)
private def m3Eps : NullExtMonoid := (nullGen : NullExtMonoid)

private lemma m3_cases (x : NullExtMonoid) : x = m3Zero ∨ x = 1 ∨ x = m3Eps := by
  cases x using WithOne.cases_on with
  | one => exact Or.inr (Or.inl rfl)
  | coe u =>
    rcases finMonogenic_two_one_eq u with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

private lemma m3Zero_mul (x : NullExtMonoid) : m3Zero * x = m3Zero := by
  cases x using WithOne.cases_on with
  | one => exact mul_one m3Zero
  | coe u =>
    change ((nullZero * u : FinMonogenic 2 1) : NullExtMonoid) = m3Zero
    rw [finMonogenic_two_one_mul]; rfl

private lemma mul_m3Zero (x : NullExtMonoid) : x * m3Zero = m3Zero := by
  rw [mul_comm, m3Zero_mul]

private lemma m3Eps_mul_m3Eps : m3Eps * m3Eps = m3Zero := by
  change ((nullGen * nullGen : FinMonogenic 2 1) : NullExtMonoid) = m3Zero; rfl

private lemma m3Zero_ne_one : m3Zero ≠ (1 : NullExtMonoid) := WithOne.coe_ne_one
private lemma m3Eps_ne_one : m3Eps ≠ (1 : NullExtMonoid) := WithOne.coe_ne_one
private lemma m3Zero_ne_m3Eps : m3Zero ≠ m3Eps :=
  fun h ↦ nullGen_ne_nullZero (WithOne.coe_inj.mp h).symm

private lemma m3_isIdempotentElem_iff {x : NullExtMonoid} :
    IsIdempotentElem x ↔ x = m3Zero ∨ x = 1 := by
  rcases m3_cases x with rfl | rfl | rfl
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ m3Zero_mul m3Zero⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ IsIdempotentElem.one⟩
  · refine ⟨fun h ↦ False.elim (m3Zero_ne_m3Eps (m3Eps_mul_m3Eps.symm.trans h)), ?_⟩
    rintro (h | h)
    · exact absurd h.symm m3Zero_ne_m3Eps
    · exact absurd h m3Eps_ne_one

private lemma m3_greenRTilde_eps_one : GreenRTilde m3Eps (1 : NullExtMonoid) := by
  intro e he
  rcases m3_isIdempotentElem_iff.mp he with rfl | rfl
  · rw [m3Zero_mul, mul_one]
    exact ⟨fun h ↦ False.elim (m3Zero_ne_m3Eps h), fun h ↦ False.elim (m3Zero_ne_one h)⟩
  · rw [one_mul, one_mul]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma m3_not_greenRStar_eps_one : ¬ GreenRStar m3Eps (1 : NullExtMonoid) := by
  rw [greenRStar_monoid_iff]
  intro h
  have h1 := (h m3Eps m3Zero).mp (by rw [m3Eps_mul_m3Eps, m3Zero_mul])
  rw [mul_one, mul_one] at h1
  exact m3Zero_ne_m3Eps h1.symm

private lemma m3_isWeaklyLeftAdequate : IsWeaklyLeftAdequate NullExtMonoid := by
  rw [commSemigroup_isWeaklyLeftAdequate_iff]
  intro x
  rcases m3_cases x with rfl | rfl | rfl
  · exact ⟨m3Zero, m3Zero_mul m3Zero, GreenRTilde.refl m3Zero⟩
  · exact ⟨1, IsIdempotentElem.one, GreenRTilde.refl 1⟩
  · exact ⟨1, IsIdempotentElem.one, m3_greenRTilde_eps_one⟩

private def m3Idx : NullExtMonoid → Fin 3 :=
  WithOne.recOneCoe ⟨1, by omega⟩ fun u ↦
    match u.val with | ⟨0, _⟩ => ⟨2, by omega⟩ | ⟨1, _⟩ => ⟨0, by omega⟩

private def m3EquivFin3 : Fin 3 ≃ NullExtMonoid where
  toFun i := match i with | ⟨0, _⟩ => m3Zero | ⟨1, _⟩ => 1 | ⟨2, _⟩ => m3Eps
  invFun := m3Idx
  left_inv i := by rcases i with ⟨_ | _ | _ | n, hi⟩ <;> first | rfl | omega
  right_inv x := by rcases m3_cases x with rfl | rfl | rfl <;> rfl

private instance instFintypeNullExtMonoid : Fintype NullExtMonoid :=
  Fintype.ofEquiv (Fin 3) m3EquivFin3

/-- On a finite commutative monoid ($M(2, 1)^1 = \{0, 1, \varepsilon\}$ with $\varepsilon^2 = 0$),
the extended Green relation $\widetilde{\mathcal{R}}$ strictly contains $\mathcal{R}^*$. -/
theorem exists_greenRTilde_and_not_greenRStar :
    ∃ (S : Type u) (_ : CommMonoid S) (_ : Fintype S) (a b : S),
      GreenRTilde a b ∧ ¬ GreenRStar a b :=
  let φ : NullExtMonoid ≃* ULift.{u} NullExtMonoid := _root_.MulEquiv.ulift.symm
  ⟨ULift.{u} NullExtMonoid, inferInstance, inferInstance, ULift.up m3Eps, ULift.up 1,
    (PaperLib.MulEquiv.greenRTilde_iff φ).mpr m3_greenRTilde_eps_one,
    fun h ↦ m3_not_greenRStar_eps_one (φ.greenRStar_iff.mp h)⟩

/-- On the $3$-element commutative monoid $M_3 = \{0, 1, \varepsilon\}$ ($\varepsilon^2 = 0$),
$M_3$ is weakly left adequate and satisfies the left ample law $a e = (a e)^+ a$ and (LR3)
$(a^+ b)^+ = a^+ b^+$, yet `hS.plus` is not a left restriction unary operation and $M_3$ is not
weakly left ample. -/
theorem exists_isWeaklyLeftAdequate_and_not_isWeaklyLeftAmple :
    ∃ (S : Type u) (_ : CommMonoid S) (_ : Fintype S) (hS : IsWeaklyLeftAdequate S),
      (∀ a e : S, IsIdempotentElem e → a * e = hS.plus (a * e) * a) ∧
        (∀ a b : S, hS.plus (hS.plus a * b) = hS.plus a * hS.plus b) ∧
        ¬ IsLeftRestrictionUnaryOp S hS.plus ∧ ¬ IsWeaklyLeftAmple S := by
  let φ : NullExtMonoid ≃* ULift.{u} NullExtMonoid := _root_.MulEquiv.ulift.symm
  have hS : IsWeaklyLeftAdequate (ULift.{u} NullExtMonoid) :=
    (PaperLib.MulEquiv.isWeaklyLeftAdequate_iff φ).mp m3_isWeaklyLeftAdequate
  have hplusEps : hS.plus (ULift.up m3Eps) = 1 :=
    hS.plus_unique IsIdempotentElem.one
      ((PaperLib.MulEquiv.greenRTilde_iff φ).mpr m3_greenRTilde_eps_one)
  have hplusZero : hS.plus (ULift.up m3Zero) = ULift.up m3Zero :=
    hS.plus_of_isIdempotentElem ((map_isIdempotentElem_iff φ).mpr (m3Zero_mul m3Zero))
  refine ⟨ULift.{u} NullExtMonoid, inferInstance, inferInstance, hS,
    fun a e he ↦ hS.ample_left_of_commSemigroup a he, fun a b ↦ ?_, fun hu ↦ ?_, fun hWLA ↦ ?_⟩
  · rcases a with ⟨a⟩; rcases m3_cases a with rfl | rfl | rfl
    · have hmz (z : ULift.{u} NullExtMonoid) : ULift.up.{u} m3Zero * z = ULift.up m3Zero :=
        ULift.ext (m3Zero_mul z.down)
      rw [hplusZero, hmz, hplusZero, hmz]
    · have h1 : (⟨1⟩ : ULift.{u} NullExtMonoid) = 1 := rfl
      rw [h1, hS.plus_of_isIdempotentElem IsIdempotentElem.one, one_mul, one_mul]
    · rw [hplusEps, one_mul, one_mul]
  · have h4 := congrArg ULift.down (hu.2.2.2 (ULift.up m3Eps) (ULift.up m3Eps))
    have hmul : ULift.up.{u} m3Eps * ULift.up.{u} m3Eps = ULift.up.{u} m3Zero :=
      congrArg ULift.up m3Eps_mul_m3Eps
    rw [hplusEps, hmul, hplusZero] at h4
    change m3Eps * 1 = m3Zero * m3Eps at h4
    rw [mul_one, m3Zero_mul] at h4; exact m3Zero_ne_m3Eps h4.symm
  · have hRT : GreenRTilde (φ (m3Eps * m3Eps)) (φ (m3Eps * 1)) := by
      simpa only [map_mul] using hWLA.greenRTilde_mul_left
        ((PaperLib.MulEquiv.greenRTilde_iff φ).mpr m3_greenRTilde_eps_one) (φ m3Eps)
    have hRT' : GreenRTilde m3Zero m3Eps := by
      have h0 := (PaperLib.MulEquiv.greenRTilde_iff φ).mp hRT; rwa [m3Eps_mul_m3Eps, mul_one] at h0
    have h0 := (hRT' m3Zero (m3Zero_mul m3Zero)).mp (m3Zero_mul m3Zero)
    rw [m3Zero_mul] at h0; exact m3Zero_ne_m3Eps h0

private def m4Carrier : Set (NullExtMonoid × NullExtMonoid) :=
  {(m3Zero, m3Zero), (1, m3Zero), (1, 1), (m3Zero, m3Eps)}

private def m4Submonoid : Submonoid (NullExtMonoid × NullExtMonoid) where
  carrier := m4Carrier
  one_mem' := Or.inr (Or.inr (Or.inl rfl))
  mul_mem' {x y} hx hy := by
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals
      simp only [Prod.mk_mul_mk, m3Zero_mul, mul_m3Zero, one_mul, mul_one, m3Eps_mul_m3Eps]
      (first
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))

private abbrev FourElemMonoid : Type := m4Submonoid
private def m4Zero : FourElemMonoid := ⟨(m3Zero, m3Zero), Or.inl rfl⟩
private def m4Idem : FourElemMonoid := ⟨(1, m3Zero), Or.inr (Or.inl rfl)⟩
private def m4Nilp : FourElemMonoid := ⟨(m3Zero, m3Eps), Or.inr (Or.inr (Or.inr rfl))⟩

private lemma m4_cases (x : FourElemMonoid) : x = m4Zero ∨ x = m4Idem ∨ x = 1 ∨ x = m4Nilp := by
  rcases x with ⟨_, rfl | rfl | rfl | rfl⟩ <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

private lemma m4Zero_mul (x : FourElemMonoid) : m4Zero * x = m4Zero :=
  Subtype.ext (Prod.ext (m3Zero_mul x.1.1) (m3Zero_mul x.1.2))
private lemma m4Idem_mul_self : m4Idem * m4Idem = m4Idem :=
  Subtype.ext (Prod.ext (one_mul 1) (m3Zero_mul m3Zero))
private lemma m4Idem_mul_nilp : m4Idem * m4Nilp = m4Zero :=
  Subtype.ext (Prod.ext (one_mul m3Zero) (m3Zero_mul m3Eps))
private lemma m4Nilp_mul_self : m4Nilp * m4Nilp = m4Zero :=
  Subtype.ext (Prod.ext (m3Zero_mul m3Zero) m3Eps_mul_m3Eps)

private lemma m4Zero_ne_idem : m4Zero ≠ m4Idem :=
  fun h ↦ m3Zero_ne_one (congrArg (fun u : FourElemMonoid ↦ u.1.1) h)
private lemma m4Zero_ne_one : m4Zero ≠ (1 : FourElemMonoid) :=
  fun h ↦ m3Zero_ne_one (congrArg (fun u : FourElemMonoid ↦ u.1.1) h)
private lemma m4Zero_ne_nilp : m4Zero ≠ m4Nilp :=
  fun h ↦ m3Zero_ne_m3Eps (congrArg (fun u : FourElemMonoid ↦ u.1.2) h)
private lemma m4Idem_ne_one : m4Idem ≠ (1 : FourElemMonoid) :=
  fun h ↦ m3Zero_ne_one (congrArg (fun u : FourElemMonoid ↦ u.1.2) h)
private lemma m4Idem_ne_nilp : m4Idem ≠ m4Nilp :=
  fun h ↦ m3Zero_ne_one (congrArg (fun u : FourElemMonoid ↦ u.1.1) h).symm
private lemma m4Nilp_ne_one : m4Nilp ≠ (1 : FourElemMonoid) :=
  fun h ↦ m3Zero_ne_one (congrArg (fun u : FourElemMonoid ↦ u.1.1) h)

private lemma m4_isIdempotentElem_iff {x : FourElemMonoid} :
    IsIdempotentElem x ↔ x = m4Zero ∨ x = m4Idem ∨ x = 1 := by
  rcases m4_cases x with rfl | rfl | rfl | rfl
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ m4Zero_mul m4Zero⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ m4Idem_mul_self⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ IsIdempotentElem.one⟩
  · refine ⟨fun h ↦ False.elim (m4Zero_ne_nilp (m4Nilp_mul_self.symm.trans h)), ?_⟩
    rintro (h | h | h)
    · exact absurd h.symm m4Zero_ne_nilp
    · exact absurd h.symm m4Idem_ne_nilp
    · exact absurd h m4Nilp_ne_one

private lemma m4_greenRTilde_nilp_one : GreenRTilde m4Nilp (1 : FourElemMonoid) := by
  intro e he
  rcases m4_isIdempotentElem_iff.mp he with rfl | rfl | rfl
  · rw [m4Zero_mul, mul_one]
    exact ⟨fun h ↦ False.elim (m4Zero_ne_nilp h), fun h ↦ False.elim (m4Zero_ne_one h)⟩
  · rw [m4Idem_mul_nilp, mul_one]
    exact ⟨fun h ↦ False.elim (m4Zero_ne_nilp h), fun h ↦ False.elim (m4Idem_ne_one h)⟩
  · rw [one_mul, one_mul]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma m4_isWeaklyLeftAdequate : IsWeaklyLeftAdequate FourElemMonoid := by
  rw [commSemigroup_isWeaklyLeftAdequate_iff]
  intro x
  rcases m4_cases x with rfl | rfl | rfl | rfl
  · exact ⟨m4Zero, m4Zero_mul m4Zero, GreenRTilde.refl m4Zero⟩
  · exact ⟨m4Idem, m4Idem_mul_self, GreenRTilde.refl m4Idem⟩
  · exact ⟨1, IsIdempotentElem.one, GreenRTilde.refl 1⟩
  · exact ⟨1, IsIdempotentElem.one, m4_greenRTilde_nilp_one⟩

private lemma m4_not_greenRTilde_mul_left :
    ¬ GreenRTilde (m4Idem * m4Nilp) (m4Idem * (1 : FourElemMonoid)) := by
  rw [m4Idem_mul_nilp, mul_one]
  intro h
  have h0 := (h m4Zero (m4Zero_mul m4Zero)).mp (m4Zero_mul m4Zero)
  rw [m4Zero_mul] at h0
  exact m4Zero_ne_idem h0

private def m4Idx (x : FourElemMonoid) : Fin 4 :=
  match m3Idx x.1.1, m3Idx x.1.2 with
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨0, by omega⟩ | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨2, by omega⟩ | _, _ => ⟨3, by omega⟩

private def m4EquivFin4 : Fin 4 ≃ FourElemMonoid where
  toFun i := match i with
    | ⟨0, _⟩ => m4Zero | ⟨1, _⟩ => m4Idem | ⟨2, _⟩ => 1 | ⟨3, _⟩ => m4Nilp
  invFun := m4Idx
  left_inv i := by rcases i with ⟨_ | _ | _ | _ | n, hi⟩ <;> first | rfl | omega
  right_inv x := by rcases m4_cases x with rfl | rfl | rfl | rfl <;> rfl

private instance instFintypeFourElemMonoid : Fintype FourElemMonoid :=
  Fintype.ofEquiv (Fin 4) m4EquivFin4

/-- On the $4$-element commutative weakly left adequate monoid $\{0, e, 1, a\}$ ($e^2 = e$,
$e a = a^2 = 0$), $\widetilde{\mathcal{R}}$ fails compatibility under left multiplication by the
idempotent $e \in E(S)$: $a \mathrel{\widetilde{\mathcal{R}}} 1$ holds while
$e a \not\mathrel{\widetilde{\mathcal{R}}} e \cdot 1$. -/
theorem exists_isWeaklyLeftAdequate_and_not_mul_idem_greenRTilde :
    ∃ (S : Type u) (_ : CommMonoid S) (_ : Fintype S) (_ : IsWeaklyLeftAdequate S)
      (e a b : S), IsIdempotentElem e ∧ GreenRTilde a b ∧ ¬ GreenRTilde (e * a) (e * b) :=
  let φ : FourElemMonoid ≃* ULift.{u} FourElemMonoid := _root_.MulEquiv.ulift.symm
  ⟨ULift.{u} FourElemMonoid, inferInstance, inferInstance,
    (PaperLib.MulEquiv.isWeaklyLeftAdequate_iff φ).mp m4_isWeaklyLeftAdequate,
    ULift.up m4Idem, ULift.up m4Nilp, ULift.up 1,
    (map_isIdempotentElem_iff φ).mpr m4Idem_mul_self,
    (PaperLib.MulEquiv.greenRTilde_iff φ).mpr m4_greenRTilde_nilp_one,
    fun h ↦ m4_not_greenRTilde_mul_left fun e he ↦ by
      have h1 := h (ULift.up e) (congrArg ULift.up he)
      exact ⟨fun ha ↦ congrArg ULift.down (h1.mp (congrArg ULift.up ha)),
        fun hb ↦ congrArg ULift.down (h1.mpr (congrArg ULift.up hb))⟩⟩

@[ext]
private structure PTrans3 where
  toFun : Fin 3 → Option (Fin 3)

private instance instMonoidPTrans3 : Monoid PTrans3 where
  mul f g := ⟨fun i ↦ (f.toFun i).bind g.toFun⟩
  one := ⟨some⟩
  mul_assoc f g h := PTrans3.ext (funext fun i ↦ by
    change ((f.toFun i).bind g.toFun).bind h.toFun =
      (f.toFun i).bind (fun x ↦ (g.toFun x).bind h.toFun)
    cases f.toFun i <;> rfl)
  one_mul _ := PTrans3.ext (funext fun _ ↦ rfl)
  mul_one f := PTrans3.ext (funext fun i ↦ by
    change (f.toFun i).bind some = f.toFun i; cases f.toFun i <;> rfl)

private def pTransDom (f : PTrans3) : PTrans3 :=
  ⟨fun i ↦ if (f.toFun i).isSome then some i else none⟩

private lemma pTrans_mul_apply (f g : PTrans3) (i : Fin 3) :
    (f * g).toFun i = (f.toFun i).bind g.toFun := rfl

private lemma pTransDom_isLeftRestrictionUnaryOp :
    IsLeftRestrictionUnaryOp PTrans3 pTransDom := by
  refine ⟨fun f ↦ PTrans3.ext (funext fun i ↦ ?_), fun f g ↦ PTrans3.ext (funext fun i ↦ ?_),
    fun f g ↦ PTrans3.ext (funext fun i ↦ ?_), fun f g ↦ PTrans3.ext (funext fun i ↦ ?_)⟩
  · cases h : f.toFun i <;> simp [pTransDom, pTrans_mul_apply, h]
  · cases hf : f.toFun i <;> cases hg : g.toFun i <;>
      simp [pTransDom, pTrans_mul_apply, hf, hg]
  · cases hf : f.toFun i <;> cases hg : g.toFun i <;>
      simp [pTransDom, pTrans_mul_apply, hf, hg]
  · cases hf : f.toFun i with
    | none => simp [pTransDom, pTrans_mul_apply, hf]
    | some j => cases hg : g.toFun j <;> simp [pTransDom, pTrans_mul_apply, hf, hg]

private def s7Fun (a b c : Option (Fin 3)) : PTrans3 :=
  ⟨fun i ↦ match i.val with | 0 => a | 1 => b | _ => c⟩

private inductive S7Idx | zero | x | e | one | y | a | b deriving DecidableEq

private def s7Eval : S7Idx → PTrans3
  | .zero => s7Fun none none none | .x => s7Fun (some 0) none none
  | .e => s7Fun (some 0) (some 1) none | .one => 1 | .y => s7Fun (some 1) none none
  | .a => s7Fun (some 2) (some 2) none | .b => s7Fun (some 2) none none

private def s7Mul : S7Idx → S7Idx → S7Idx
  | .zero, _ => .zero
  | .x, .zero => .zero | .x, .x | .x, .e | .x, .one => .x | .x, .y => .y | .x, .a | .x, .b => .b
  | .e, .zero => .zero | .e, .x => .x | .e, .e | .e, .one => .e | .e, .y => .y
  | .e, .a => .a | .e, .b => .b | .one, j => j
  | .y, .e | .y, .one => .y | .y, .a => .b | .y, _ => .zero
  | .a, .one => .a | .a, _ => .zero | .b, .one => .b | .b, _ => .zero

private def s7Dom : S7Idx → S7Idx
  | .zero => .zero | .x | .y | .b => .x | .e | .a => .e | .one => .one

private lemma pTrans3_ext_fin3 {f g : PTrans3}
    (h0 : f.toFun 0 = g.toFun 0) (h1 : f.toFun 1 = g.toFun 1)
    (h2 : f.toFun 2 = g.toFun 2) : f = g := by
  refine PTrans3.ext (funext fun z ↦ ?_)
  rcases z with ⟨_ | _ | _ | n, hz⟩ <;> first | exact h0 | exact h1 | exact h2 | omega

private lemma s7Eval_mul (i j : S7Idx) : s7Eval i * s7Eval j = s7Eval (s7Mul i j) := by
  cases i <;> cases j <;> apply pTrans3_ext_fin3 <;> rfl

private lemma s7Eval_dom (i : S7Idx) : pTransDom (s7Eval i) = s7Eval (s7Dom i) := by
  cases i <;> apply pTrans3_ext_fin3 <;> rfl

private def s7Inv (f : PTrans3) : S7Idx :=
  match f.toFun 0 with
  | none => .zero
  | some i0 =>
    if i0.val = 0 then
      match f.toFun 1, f.toFun 2 with
      | none, _ => .x | some _, none => .e | some _, some _ => .one
    else if i0.val = 1 then .y
    else match f.toFun 1 with | some _ => .a | none => .b

private lemma s7Inv_s7Eval (i : S7Idx) : s7Inv (s7Eval i) = i := by cases i <;> rfl

private lemma s7Eval_injective : Function.Injective s7Eval := fun i j h ↦ by
  have hi := congrArg s7Inv h
  rwa [s7Inv_s7Eval, s7Inv_s7Eval] at hi

private def s7Submonoid : Submonoid PTrans3 where
  carrier := Set.range s7Eval
  one_mem' := ⟨.one, rfl⟩
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨s7Mul i j, (s7Eval_mul i j).symm⟩

private abbrev S7Monoid : Type := s7Submonoid

private def s7Mk (i : S7Idx) : S7Monoid := ⟨s7Eval i, i, rfl⟩

private lemma s7Mk_mul (i j : S7Idx) : s7Mk i * s7Mk j = s7Mk (s7Mul i j) :=
  Subtype.ext (s7Eval_mul i j)

private lemma s7Mk_injective : Function.Injective s7Mk :=
  fun _ _ h ↦ s7Eval_injective (congrArg Subtype.val h)

private def s7IdxEquivFin7 : Fin 7 ≃ S7Idx where
  toFun i := match i with
    | ⟨0, _⟩ => .zero | ⟨1, _⟩ => .x | ⟨2, _⟩ => .e | ⟨3, _⟩ => .one
    | ⟨4, _⟩ => .y | ⟨5, _⟩ => .a | ⟨6, _⟩ => .b
  invFun i := match i with
    | .zero => ⟨0, by omega⟩ | .x => ⟨1, by omega⟩ | .e => ⟨2, by omega⟩
    | .one => ⟨3, by omega⟩ | .y => ⟨4, by omega⟩ | .a => ⟨5, by omega⟩
    | .b => ⟨6, by omega⟩
  left_inv i := by rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> first | rfl | omega
  right_inv i := by cases i <;> rfl

private def s7EquivFin7 : Fin 7 ≃ S7Monoid where
  toFun k := s7Mk (s7IdxEquivFin7 k)
  invFun f := s7IdxEquivFin7.symm (s7Inv f.1)
  left_inv k := by
    change s7IdxEquivFin7.symm (s7Inv (s7Eval (s7IdxEquivFin7 k))) = k
    rw [s7Inv_s7Eval, s7IdxEquivFin7.symm_apply_apply]
  right_inv f := by
    rcases f with ⟨_, i, rfl⟩
    change s7Mk (s7IdxEquivFin7 (s7IdxEquivFin7.symm (s7Inv (s7Eval i)))) = s7Mk i
    rw [s7Inv_s7Eval, s7IdxEquivFin7.apply_symm_apply]

private instance instFintypeS7Monoid : Fintype S7Monoid := Fintype.ofEquiv (Fin 7) s7EquivFin7

private lemma s7_dom_mem : ∀ f ∈ s7Submonoid, pTransDom f ∈ s7Submonoid := by
  rintro _ ⟨i, rfl⟩; exact ⟨s7Dom i, (s7Eval_dom i).symm⟩

private lemma s7_isFullLeftRestrictionUnaryOp :
    IsFullLeftRestrictionUnaryOp S7Monoid
      (fun x : S7Monoid ↦ ⟨pTransDom x.1, s7_dom_mem x.1 x.2⟩) := by
  refine ⟨isLeftRestrictionUnaryOp_subsemigroup pTransDom_isLeftRestrictionUnaryOp
    s7Submonoid.toSubsemigroup s7_dom_mem, fun e he ↦ ?_⟩
  rcases e with ⟨_, i, rfl⟩
  have hsq : s7Mul i i = i := s7Mk_injective (by rw [← s7Mk_mul]; exact he.eq)
  apply Subtype.ext
  change pTransDom (s7Eval i) = s7Eval i
  rw [s7Eval_dom]
  cases i <;> first | rfl | exact absurd hsq (by decide)

private lemma s7_not_isLeftAmple : ¬ IsLeftAmple S7Monoid := fun hLA ↦ by
  obtain ⟨i, hi⟩ := (hLA.plus (s7Mk .a)).2
  have hp : hLA.plus (s7Mk .a) = s7Mk i := Subtype.ext hi.symm
  have hid : IsIdempotentElem (s7Mk i) := hp ▸ hLA.plus_isIdempotentElem (s7Mk .a)
  have hsq : s7Mul i i = i := s7Mk_injective (by rw [← s7Mk_mul]; exact hid.eq)
  have hR : GreenRStar (s7Mk .a) (s7Mk i) := hp ▸ hLA.plus_greenRStar (s7Mk .a)
  rw [greenRStar_monoid_iff] at hR
  cases i with
  | zero =>
    have h0 := (hR (s7Mk .zero) 1).mpr (by rw [one_mul, s7Mk_mul]; rfl)
    rw [one_mul] at h0
    exact S7Idx.noConfusion (s7Mk_injective ((s7Mk_mul .zero .a).symm.trans h0))
  | x =>
    have hx := (hR (s7Mk .x) 1).mpr (by rw [one_mul, s7Mk_mul]; rfl)
    rw [one_mul] at hx
    exact S7Idx.noConfusion (s7Mk_injective ((s7Mk_mul .x .a).symm.trans hx))
  | e =>
    have heq := (hR (s7Mk .x) (s7Mk .y)).mp (by rw [s7Mk_mul, s7Mk_mul]; rfl)
    rw [s7Mk_mul, s7Mk_mul] at heq
    exact S7Idx.noConfusion (s7Mk_injective heq)
  | one =>
    have heq := (hR (s7Mk .zero) (s7Mk .a)).mp (by rw [s7Mk_mul, s7Mk_mul]; rfl)
    rw [s7Mk_mul, s7Mk_mul] at heq
    exact S7Idx.noConfusion (s7Mk_injective heq)
  | y | a | b => exact absurd hsq (by decide)

/-- There exists a finite (noncommutative) monoid $S_7$ of cardinality $7$ that is weakly left
ample with an $E(S_7)$-full left restriction `plus` operation, yet is not left ample. -/
theorem exists_isWeaklyLeftAmple_and_not_isLeftAmple :
    ∃ (S : Type u) (_ : Monoid S) (_ : Fintype S) (hS : IsWeaklyLeftAmple S),
      IsFullLeftRestrictionUnaryOp S hS.plus ∧ ¬ IsLeftAmple S :=
  let φ : S7Monoid ≃* ULift.{u} S7Monoid := _root_.MulEquiv.ulift.symm
  let hS : IsWeaklyLeftAmple (ULift.{u} S7Monoid) :=
    (PaperLib.MulEquiv.isWeaklyLeftAmple_iff φ).mp s7_isFullLeftRestrictionUnaryOp.isWeaklyLeftAmple
  ⟨ULift.{u} S7Monoid, inferInstance, inferInstance, hS, hS.isFullLeftRestrictionUnaryOp_plus,
    fun hLA ↦ s7_not_isLeftAmple (isLeftAmple_down hLA)⟩

@[ext]
private structure MInfty where
  n : ℕ
  b : Bool
  hb : n ≠ 1 → b = false

private def mInftyOne : MInfty := ⟨0, false, fun _ ↦ rfl⟩

private def mInftyMul (x y : MInfty) : MInfty where
  n := x.n + y.n
  b := if x.n + y.n = 1 then x.b || y.b else false
  hb h := by split_ifs with h1 <;> [exact absurd h1 h; rfl]

private lemma mInfty_one_mul (x : MInfty) : mInftyMul mInftyOne x = x := by
  refine MInfty.ext (Nat.zero_add x.n) ?_
  change (if 0 + x.n = 1 then false || x.b else false) = x.b
  split_ifs with h
  · cases x.b <;> rfl
  · exact (x.hb (by omega)).symm

private lemma mInfty_mul_comm (x y : MInfty) : mInftyMul x y = mInftyMul y x := by
  refine MInfty.ext (Nat.add_comm x.n y.n) ?_
  change (if x.n + y.n = 1 then x.b || y.b else false) =
    if y.n + x.n = 1 then y.b || x.b else false
  rw [Nat.add_comm x.n y.n]
  split_ifs
  · cases x.b <;> cases y.b <;> rfl
  · rfl

private lemma mInfty_mul_one (x : MInfty) : mInftyMul x mInftyOne = x :=
  (mInfty_mul_comm x mInftyOne).trans (mInfty_one_mul x)

private lemma mInfty_eq_one_of_n_zero {w : MInfty} (hw : w.n = 0) : w = mInftyOne :=
  MInfty.ext hw (w.hb (by omega))

private lemma mInfty_mul_assoc (x y z : MInfty) :
    mInftyMul (mInftyMul x y) z = mInftyMul x (mInftyMul y z) := by
  by_cases h1 : x.n + y.n + z.n = 1
  · have hsplit : (x.n = 1 ∧ y.n = 0 ∧ z.n = 0) ∨
        (x.n = 0 ∧ y.n = 1 ∧ z.n = 0) ∨ (x.n = 0 ∧ y.n = 0 ∧ z.n = 1) := by omega
    rcases hsplit with ⟨_, hy, hz⟩ | ⟨hx, _, hz⟩ | ⟨hx, hy, _⟩
    · rw [mInfty_eq_one_of_n_zero hy, mInfty_eq_one_of_n_zero hz]
      simp only [mInfty_mul_one]
    · rw [mInfty_eq_one_of_n_zero hx, mInfty_eq_one_of_n_zero hz]
      simp only [mInfty_one_mul, mInfty_mul_one]
    · rw [mInfty_eq_one_of_n_zero hx, mInfty_eq_one_of_n_zero hy]
      simp only [mInfty_one_mul]
  · refine MInfty.ext (Nat.add_assoc x.n y.n z.n) ?_
    change (if x.n + y.n + z.n = 1 then _ else false) =
      if x.n + (y.n + z.n) = 1 then _ else false
    have h1' : x.n + (y.n + z.n) ≠ 1 := by omega
    simp only [h1, h1', ↓reduceIte]

private instance instCommMonoidMInfty : CommMonoid MInfty where
  mul := mInftyMul
  one := mInftyOne
  mul_assoc := mInfty_mul_assoc
  one_mul := mInfty_one_mul
  mul_one := mInfty_mul_one
  mul_comm := mInfty_mul_comm

private lemma mInfty_isIdempotentElem_iff {e : MInfty} : IsIdempotentElem e ↔ e = 1 := by
  refine ⟨fun he ↦ ?_, fun h ↦ h ▸ IsIdempotentElem.one⟩
  have hn : e.n + e.n = e.n := congrArg MInfty.n he
  exact mInfty_eq_one_of_n_zero (by omega)

private lemma mInfty_greenRTilde (a b : MInfty) : GreenRTilde a b := fun e he ↦ by
  rw [mInfty_isIdempotentElem_iff.mp he, one_mul, one_mul]
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma mInfty_isWeaklyLeftAmple : IsWeaklyLeftAmple MInfty :=
  commSemigroup_isWeaklyLeftAmple_iff.mpr
    ⟨fun a ↦ ⟨1, IsIdempotentElem.one, mInfty_greenRTilde a 1⟩,
      fun _ _ _ _ ↦ mInfty_greenRTilde _ _⟩

private lemma mInfty_not_isLeftAmple : ¬ IsLeftAmple MInfty := fun hLA ↦ by
  let p0 : MInfty := ⟨1, false, fun h ↦ absurd rfl h⟩
  let p1 : MInfty := ⟨1, true, fun h ↦ absurd rfl h⟩
  have hne : p0 ≠ p1 := fun h ↦ Bool.noConfusion (congrArg MInfty.b h)
  have he : hLA.plus p0 = 1 := mInfty_isIdempotentElem_iff.mp (hLA.plus_isIdempotentElem p0)
  have hR : GreenRStar p0 1 := he ▸ hLA.plus_greenRStar p0
  rw [greenRStar_monoid_iff] at hR
  have hmul : p0 * p0 = p1 * p0 := by
    refine MInfty.ext rfl ?_
    have hne1 : 1 + 1 ≠ 1 := by omega
    change (if 1 + 1 = 1 then false || false else false) =
      if 1 + 1 = 1 then true || false else false
    simp only [hne1, ↓reduceIte]
  have h1 := (hR p0 p1).mp hmul
  rw [mul_one, mul_one] at h1
  exact hne h1

/-- There exists an (infinite) commutative monoid $M_\infty$ that is weakly left ample with an
$E(M_\infty)$-full left restriction `plus` operation, yet is not left ample. -/
theorem exists_commMonoid_isWeaklyLeftAmple_and_not_isLeftAmple :
    ∃ (S : Type u) (_ : CommMonoid S) (hS : IsWeaklyLeftAmple S),
      IsFullLeftRestrictionUnaryOp S hS.plus ∧ ¬ IsLeftAmple S :=
  let φ : MInfty ≃* ULift.{u} MInfty := _root_.MulEquiv.ulift.symm
  let hS : IsWeaklyLeftAmple (ULift.{u} MInfty) :=
    (PaperLib.MulEquiv.isWeaklyLeftAmple_iff φ).mp mInfty_isWeaklyLeftAmple
  ⟨ULift.{u} MInfty, inferInstance, hS, hS.isFullLeftRestrictionUnaryOp_plus,
    fun hLA ↦ mInfty_not_isLeftAmple (isLeftAmple_down hLA)⟩

end SeparatingCounterexamples

end Semigroup

end PaperLib
