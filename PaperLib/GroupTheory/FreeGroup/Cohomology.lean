/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.Schreier
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation

import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import PaperLib.GroupTheory.FreeGroup.FoxCalculus
import PaperLib.GroupTheory.FreeGroup.SchreierRank

/-!
# Free Group Cohomology Vanishing, Cocycle Trivialization, and Kernel Rank

Using the integral Fox differential calculus from `PaperLib.GroupTheory.FreeGroup.FoxCalculus`
(transferred to an arbitrary commutative coefficient ring $k$ via the integer-cast algebra map),
this module constructs the canonical length-$1$ projective resolution of the trivial
$\mathrm{FreeGroup}\,\alpha$-representation $k$:
\[
  0 \longrightarrow \bigoplus_{a \in \alpha} k[\mathrm{FreeGroup}\,\alpha]
    \xrightarrow{\;d_1\;} k[\mathrm{FreeGroup}\,\alpha]
    \xrightarrow{\;\varepsilon\;} k \longrightarrow 0,
\]
where $\varepsilon$ is the coefficient-sum augmentation and $d_1$ maps the $a$-th free basis
generator to $\mathrm{of}(a) - 1$. Exactness at $k[\mathrm{FreeGroup}\,\alpha]$ follows from Fox's
fundamental augmentation identity on finite subsets, while injectivity of $d_1$ follows from the
$k$-linear Fox partial derivatives $\partial / \partial x_a$.

Because the resolution vanishes in homological degrees $\ge 2$, every free group has
cohomological dimension at most $1$: $H^{n+2}(G, A) = 0$ for every `[IsFreeGroup G]` and every
representation $A$. Combining degree-$4$ and degree-$3$ vanishing with Nielsen--Schreier for
$\ker(\rho)$ yields normalized $3$-cochain trivializations of normalized $4$-cocycles pulled back
along $\rho : \mathrm{FreeGroup}\,\alpha \to Q$ whose restriction to $\ker(\rho)$ is identically
$1$, together with Schreier rank and free-group isomorphism formulas for $\ker(\rho)$ when
$\rho : \mathrm{FreeGroup}(\mathrm{Fin}\,n) \to Q$ is surjective onto a finite group $Q$. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `FreeGroup.resolutionAugmentation`: augmentation morphism
  $k[\mathrm{FreeGroup}\,\alpha] \to k$.
* `FreeGroup.resolutionDiff`: Fox-differential boundary morphism
  $\bigoplus_{a \in \alpha} k[\mathrm{FreeGroup}\,\alpha] \to k[\mathrm{FreeGroup}\,\alpha]$.
* `FreeGroup.resolutionComplex`, `FreeGroup.resolution`: explicit length-$1$ projective
  resolution of the trivial representation `Rep.trivial k (FreeGroup α) k`.

## Main results

* `FreeGroup.resolutionDiff_injective`, `FreeGroup.resolutionDiff_comp_resolutionAugmentation`,
  `FreeGroup.exists_resolutionDiff_eq_sub_augmentation`: injectivity of `FreeGroup.resolutionDiff`
  and exactness with `FreeGroup.resolutionAugmentation`.
* `FreeGroup.isZero_groupCohomology_add_two`, `FreeGroup.isZero_groupCohomology_of_two_le`,
  `IsFreeGroup.isZero_groupCohomology_add_two`, `IsFreeGroup.isZero_groupCohomology_of_two_le`:
  vanishing of `groupCohomology A d` in all degrees $d \ge 2$ for free groups.
* `IsFreeGroup.exists_normalized_coboundary_ker_eq_one`,
  `FreeGroup.exists_normalized_coboundary_ker_eq_one`: normalized $3$-cochain trivialization of a
  pulled-back normalized $4$-cocycle with trivial restriction to $\ker(\rho)$.
* `FreeGroup.rank_ker_of_surjective_finite`, `FreeGroup.card_generators_ker_of_surjective_finite`,
  `FreeGroup.kerMulEquivFreeGroupFin`: Schreier rank and free-group isomorphism
  $\ker(\rho) \simeq^* \mathrm{FreeGroup}(\mathrm{Fin}(|Q|(n - 1) + 1))$ for finite-quotient
  epimorphisms $\rho : \mathrm{FreeGroup}(\mathrm{Fin}\,n) \to Q$ ($n \ge 1$).
* `FreeGroup.not_isZero_groupCohomology_one_finTwo`,
  `FreeGroup.exists_nontrivial_normalized_fourCocycle_trivialization_finTwo`: sharpness and
  `[Nontrivial]` evaluations on `FreeGroup (Fin 2)` and `Multiplicative (ZMod 2)`.

## References

* P. J. Hilton and U. Stammbach, *A Course in Homological Algebra*, Graduate Texts in
  Mathematics **4**, Springer-Verlag, New York, 1971, ISBN 978-0-387-90033-9,
  `doi:10.1007/978-1-4684-9936-0`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, Cambridge, 1994, ISBN 0-521-43500-5,
  `doi:10.1017/cbo9781139644136`.
* R. G. Swan, *Groups of cohomological dimension one*, J. Algebra **12** (1969), 585–610,
  `doi:10.1016/0021-8693(69)90030-1`.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics,
  Springer-Verlag, Berlin, 2001, ISBN 978-3-540-41158-1,
  `doi:10.1007/978-3-642-61896-3`.

## Tags

free group, group cohomology, Fox calculus, projective resolution, cohomological dimension,
Schreier rank
-/

public section

universe u uG uM uQ uα

open CategoryTheory

/-! ### 1. Length-1 Fox Projective Resolution -/

namespace FreeGroup

section Resolution

open ZeroObject

private noncomputable def intCastMonoidAlgebraHom (k α : Type u) [CommRing k] :
    MonoidAlgebra ℤ (FreeGroup α) →+* MonoidAlgebra k (FreeGroup α) :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom (MonoidAlgebra k (FreeGroup α)))
    (MonoidAlgebra.of k (FreeGroup α)) fun z _ ↦ Int.cast_commute z _

private lemma intCastMonoidAlgebraHom_of {k α : Type u} [CommRing k] (w : FreeGroup α) :
    intCastMonoidAlgebraHom k α (MonoidAlgebra.of ℤ (FreeGroup α) w) =
      MonoidAlgebra.of k (FreeGroup α) w := by
  simp [intCastMonoidAlgebraHom, MonoidAlgebra.of_apply]

private noncomputable def foxDerivK {k α : Type u} [CommRing k] (i : α) :
    MonoidAlgebra k (FreeGroup α) →ₗ[k] MonoidAlgebra k (FreeGroup α) :=
  (Finsupp.linearCombination k fun w : FreeGroup α ↦
      intCastMonoidAlgebraHom k α (foxGroupDeriv i w)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private lemma foxDerivK_single {k α : Type u} [CommRing k] (i : α) (w : FreeGroup α) (c : k) :
    foxDerivK i (MonoidAlgebra.single w c) =
      c • intCastMonoidAlgebraHom k α (foxGroupDeriv i w) := by
  simp [foxDerivK]

private lemma foxDerivK_single_mul_of_sub_one {k α : Type u} [CommRing k] (i a : α)
    (w : FreeGroup α) (c : k) :
    foxDerivK i (MonoidAlgebra.single w c *
        (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1)) =
      c • intCastMonoidAlgebraHom k α
        (MonoidAlgebra.of ℤ (FreeGroup α) w * foxGroupDeriv i (FreeGroup.of a)) := by
  have hmul : MonoidAlgebra.single w c *
      (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1) =
      MonoidAlgebra.single (w * FreeGroup.of a) c - MonoidAlgebra.single w c := by
    rw [mul_sub, mul_one, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one]
  rw [hmul, map_sub, foxDerivK_single, foxDerivK_single, foxGroupDeriv_mul, map_add, smul_add,
    add_sub_cancel_left]

private lemma foxDerivK_mul_of_sub_one_self {k α : Type u} [CommRing k] (i : α)
    (u : MonoidAlgebra k (FreeGroup α)) :
    foxDerivK i (u * (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of i) - 1)) = u := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy]
  | single w c =>
    rw [foxDerivK_single_mul_of_sub_one, foxGroupDeriv_of_self, mul_one,
      intCastMonoidAlgebraHom_of, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]

private lemma foxDerivK_mul_of_sub_one_ne {k α : Type u} [CommRing k] {i a : α} (hia : a ≠ i)
    (u : MonoidAlgebra k (FreeGroup α)) :
    foxDerivK i (u * (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1)) = 0 := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
  | single w c =>
    rw [foxDerivK_single_mul_of_sub_one, foxGroupDeriv_of_ne hia, mul_zero, map_zero, smul_zero]

/-- Augmentation morphism $k[\mathrm{FreeGroup}\,\alpha] \to k$ from the left regular
representation to the trivial representation. -/
noncomputable def resolutionAugmentation (k α : Type u) [CommRing k] :
    Rep.leftRegular k (FreeGroup α) ⟶ Rep.trivial k (FreeGroup α) k :=
  Rep.leftRegularHom (Rep.trivial k (FreeGroup α) k) (1 : k)

/-- Definitional unfolding of `FreeGroup.resolutionAugmentation`. -/
theorem resolutionAugmentation_def (k α : Type u) [CommRing k] :
    resolutionAugmentation k α = Rep.leftRegularHom (Rep.trivial k (FreeGroup α) k) (1 : k) := by
  rw [resolutionAugmentation]

/-- On a monomial `MonoidAlgebra.single g r`, `FreeGroup.resolutionAugmentation` evaluates to
`r`. -/
@[simp]
theorem resolutionAugmentation_hom_single {k α : Type u} [CommRing k] (g : FreeGroup α) (r : k) :
    (resolutionAugmentation k α).hom (MonoidAlgebra.single g r) = r := by
  rw [resolutionAugmentation_def, Rep.leftRegularHom_hom_single, Rep.trivial_ρ_apply, smul_eq_mul,
    mul_one]

/-- `FreeGroup.resolutionAugmentation` agrees with `TauCeti.MonoidAlgebra.augmentation`. -/
theorem resolutionAugmentation_hom_eq_augmentation {k α : Type u} [CommRing k]
    (u : MonoidAlgebra k (FreeGroup α)) :
    (resolutionAugmentation k α).hom u = MonoidAlgebra.augmentation k (FreeGroup α) u := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g r => rw [resolutionAugmentation_hom_single, MonoidAlgebra.augmentation_single]

/-- Differential $\bigoplus_{a \in \alpha} k[\mathrm{FreeGroup}\,\alpha] \to
k[\mathrm{FreeGroup}\,\alpha]$ sending the $a$-th free generator to $\mathrm{of}(a) - 1$. -/
noncomputable def resolutionDiff (k α : Type u) [CommRing k] :
    Rep.free k (FreeGroup α) α ⟶ Rep.leftRegular k (FreeGroup α) :=
  Rep.freeLift k (FreeGroup α) (Rep.leftRegular k (FreeGroup α)) fun a ↦
    MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1

/-- Definitional unfolding of `FreeGroup.resolutionDiff`. -/
theorem resolutionDiff_def (k α : Type u) [CommRing k] :
    resolutionDiff k α =
      Rep.freeLift k (FreeGroup α) (Rep.leftRegular k (FreeGroup α)) fun a ↦
        MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1 := by
  rw [resolutionDiff]

/-- Evaluation of `FreeGroup.resolutionDiff` on a double-singleton generator
`Finsupp.single a (MonoidAlgebra.single g r)`. -/
@[simp]
theorem resolutionDiff_hom_single_single {k α : Type u} [CommRing k] (a : α) (g : FreeGroup α)
    (r : k) :
    (resolutionDiff k α).hom (Finsupp.single a (MonoidAlgebra.single g r)) =
      MonoidAlgebra.single g r * (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1) := by
  rw [resolutionDiff_def, Rep.hom_ofHom, Representation.freeLift_single_single]
  change r • (Representation.ofMulAction k (FreeGroup α) (FreeGroup α) g
      (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1)) = _
  simp only [map_sub, MonoidAlgebra.of_apply, MonoidAlgebra.one_def,
    Representation.ofMulAction_single, smul_eq_mul, smul_sub, MonoidAlgebra.smul_single,
    mul_sub, MonoidAlgebra.single_mul_single, mul_one]

/-- Evaluation of `FreeGroup.resolutionDiff` on a single component `Finsupp.single a u`. -/
@[simp]
theorem resolutionDiff_hom_single {k α : Type u} [CommRing k] (a : α)
    (u : MonoidAlgebra k (FreeGroup α)) :
    (resolutionDiff k α).hom (Finsupp.single a u) =
      u * (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.single_add, map_add, hx, hy, add_mul]
  | single g r => exact resolutionDiff_hom_single_single a g r

/-- Evaluation of `FreeGroup.resolutionDiff` on an arbitrary `c : α →₀ k[FreeGroup α]`. -/
theorem resolutionDiff_hom_apply {k α : Type u} [CommRing k]
    (c : α →₀ MonoidAlgebra k (FreeGroup α)) :
    (resolutionDiff k α).hom c =
      c.sum fun a u ↦ u * (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, hx, hy, Finsupp.sum_add_index']
    · intro a; simp
    · intro a u₁ u₂; simp [add_mul]
  | single a u =>
    rw [resolutionDiff_hom_single, Finsupp.sum_single_index (by simp)]

private lemma foxDerivK_resolutionDiff {k α : Type u} [CommRing k] (b : α)
    (c : Rep.free k (FreeGroup α) α) :
    foxDerivK b ((resolutionDiff k α).hom c) = c b := by
  classical
  rw [resolutionDiff_hom_apply, Finsupp.sum, map_sum]
  by_cases hb : b ∈ c.support
  · rw [Finset.sum_eq_single b]
    · exact foxDerivK_mul_of_sub_one_self b (c b)
    · intro a _ hab
      exact foxDerivK_mul_of_sub_one_ne hab (c a)
    · intro hnb; exact absurd hb hnb
  · have hcb : c b = 0 := Finsupp.notMem_support_iff.mp hb
    rw [hcb, Finset.sum_eq_zero]
    intro a ha
    have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
    exact foxDerivK_mul_of_sub_one_ne hab (c a)

/-- `FreeGroup.resolutionDiff` is injective. -/
theorem resolutionDiff_injective (k α : Type u) [CommRing k] :
    Function.Injective (resolutionDiff k α).hom := by
  intro c₁ c₂ h
  refine Finsupp.ext fun b ↦ ?_
  have h1 := congrArg (foxDerivK b) h
  rwa [foxDerivK_resolutionDiff, foxDerivK_resolutionDiff] at h1

/-- `FreeGroup.resolutionDiff` composes with `FreeGroup.resolutionAugmentation` to zero. -/
@[reassoc (attr := simp)]
theorem resolutionDiff_comp_resolutionAugmentation (k α : Type u) [CommRing k] :
    resolutionDiff k α ≫ resolutionAugmentation k α = 0 := by
  refine Rep.free_ext k (FreeGroup α) _ _ _ fun a ↦ ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom]
  change (resolutionAugmentation k α).hom ((resolutionDiff k α).hom
    (Finsupp.single a (MonoidAlgebra.single (1 : FreeGroup α) (1 : k)))) = 0
  rw [resolutionDiff_hom_single_single, ← MonoidAlgebra.one_def, one_mul, map_sub,
    MonoidAlgebra.of_apply, MonoidAlgebra.one_def, resolutionAugmentation_hom_single,
    resolutionAugmentation_hom_single, sub_self]

/-- Every element $u \in k[\mathrm{FreeGroup}\,\alpha]$ equals its augmentation scalar multiple
modulo the image of `FreeGroup.resolutionDiff`. -/
theorem exists_resolutionDiff_eq_sub_augmentation (k α : Type u) [CommRing k]
    (u : MonoidAlgebra k (FreeGroup α)) :
    ∃ c : Rep.free k (FreeGroup α) α,
      (resolutionDiff k α).hom c =
        u - MonoidAlgebra.augmentation k (FreeGroup α) u • 1 := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    rcases hx with ⟨c₁, hc₁⟩
    rcases hy with ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    rw [map_add, hc₁, hc₂, map_add, add_smul]
    abel
  | single w r =>
    obtain ⟨S, hS⟩ := exists_finset_foxGroupDeriv_eq_zero w
    let c : α →₀ MonoidAlgebra k (FreeGroup α) :=
      ∑ j ∈ S, Finsupp.single j (r • intCastMonoidAlgebraHom k α (foxGroupDeriv j w))
    refine ⟨c, ?_⟩
    have hsum : (resolutionDiff k α).hom c =
        r • intCastMonoidAlgebraHom k α
          (∑ j ∈ S, foxGroupDeriv j w *
            (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1)) := by
      dsimp only [c]
      rw [map_sum (resolutionDiff k α).hom, _root_.map_sum (intCastMonoidAlgebraHom k α),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [resolutionDiff_hom_single, _root_.map_mul, _root_.map_sub, _root_.map_one,
        intCastMonoidAlgebraHom_of, smul_mul_assoc]
    rw [hsum, sum_foxGroupDeriv_mul_sub_one_of_subset w S hS, _root_.map_sub, _root_.map_one,
      intCastMonoidAlgebraHom_of, smul_sub, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, MonoidAlgebra.augmentation_single]

/-- The length-$1$ chain complex
$0 \to \bigoplus_{a \in \alpha} k[\mathrm{FreeGroup}\,\alpha] \xrightarrow{d_1}
k[\mathrm{FreeGroup}\,\alpha]$ of projective representations of `FreeGroup α`. -/
noncomputable abbrev resolutionComplex (k α : Type u) [CommRing k] :
    ChainComplex (Rep.{u} k (FreeGroup α)) ℕ :=
  ChainComplex.of
    (fun
      | 0 => Rep.leftRegular k (FreeGroup α)
      | 1 => Rep.free k (FreeGroup α) α
      | _ + 2 => 0)
    (fun
      | 0 => resolutionDiff k α
      | _ + 1 => 0)
    (by
      rintro (_ | n) <;> exact Limits.zero_comp)

/-- Definitional unfolding of `FreeGroup.resolutionComplex`. -/
theorem resolutionComplex_def (k α : Type u) [CommRing k] :
    resolutionComplex k α =
      ChainComplex.of
        (fun
          | 0 => Rep.leftRegular k (FreeGroup α)
          | 1 => Rep.free k (FreeGroup α) α
          | _ + 2 => 0)
        (fun
          | 0 => resolutionDiff k α
          | _ + 1 => 0)
        (by
          rintro (_ | n) <;> exact Limits.zero_comp) :=
  rfl

/-- Degree-$0$ object of `FreeGroup.resolutionComplex`. -/
@[simp]
theorem resolutionComplex_X_zero (k α : Type u) [CommRing k] :
    (resolutionComplex k α).X 0 = Rep.leftRegular k (FreeGroup α) :=
  rfl

/-- Degree-$1$ object of `FreeGroup.resolutionComplex`. -/
@[simp]
theorem resolutionComplex_X_one (k α : Type u) [CommRing k] :
    (resolutionComplex k α).X 1 = Rep.free k (FreeGroup α) α :=
  rfl

/-- Degree-$n+2$ object of `FreeGroup.resolutionComplex` is zero. -/
@[simp]
theorem resolutionComplex_X_add_two (k α : Type u) [CommRing k] (n : ℕ) :
    (resolutionComplex k α).X (n + 2) = 0 :=
  rfl

/-- Differential `d 1 0` of `FreeGroup.resolutionComplex`. -/
@[simp]
theorem resolutionComplex_d_one_zero (k α : Type u) [CommRing k] :
    (resolutionComplex k α).d 1 0 = resolutionDiff k α := by
  dsimp only [resolutionComplex]
  exact ChainComplex.of_d _ _ 0

/-- Differential `d (n + 2) (n + 1)` of `FreeGroup.resolutionComplex` is zero. -/
@[simp]
theorem resolutionComplex_d_add_two (k α : Type u) [CommRing k] (n : ℕ) :
    (resolutionComplex k α).d (n + 2) (n + 1) = 0 := by
  dsimp only [resolutionComplex]
  exact ChainComplex.of_d _ _ (n + 1)

private noncomputable def resolutionπ (k α : Type u) [CommRing k] :
    resolutionComplex k α ⟶
      (ChainComplex.single₀ (Rep.{u} k (FreeGroup α))).obj (Rep.trivial k (FreeGroup α) k) :=
  ((resolutionComplex k α).toSingle₀Equiv _).symm
    ⟨resolutionAugmentation k α, by
      rw [resolutionComplex_d_one_zero]
      exact resolutionDiff_comp_resolutionAugmentation k α⟩

private lemma resolution_quasiIso (k α : Type u) [CommRing k] :
    QuasiIso (resolutionπ k α) where
  quasiIsoAt m := by
    rcases m with _ | _ | m
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      have hf0 : (resolutionπ k α).f 0 = resolutionAugmentation k α :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      constructor
      · apply (forget₂ (Rep.{u} k (FreeGroup α)) (ModuleCat.{u} k)).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff]
        intro u hu
        have hu' : (resolutionAugmentation k α).hom u = 0 := by
          change ((resolutionπ k α).f 0).hom u = 0 at hu
          rwa [hf0] at hu
        obtain ⟨c, hc⟩ := exists_resolutionDiff_eq_sub_augmentation k α u
        have haug : MonoidAlgebra.augmentation k (FreeGroup α) u = 0 := by
          rwa [← resolutionAugmentation_hom_eq_augmentation]
        rw [haug, zero_smul, sub_zero] at hc
        refine ⟨c, ?_⟩
        change ((resolutionComplex k α).d 1 0).hom c = u
        rw [resolutionComplex_d_one_zero]
        exact hc
      · rw [Rep.epi_iff_surjective]
        intro r
        let rk : k := r
        refine ⟨MonoidAlgebra.single 1 rk, ?_⟩
        change ((resolutionπ k α).f 0).hom (MonoidAlgebra.single 1 rk) = rk
        rw [hf0]
        exact resolutionAugmentation_hom_single 1 rk
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
      apply (forget₂ (Rep.{u} k (FreeGroup α)) (ModuleCat.{u} k)).reflects_exact_of_faithful
      rw [ShortComplex.moduleCat_exact_iff]
      intro c hc
      have hc' : (resolutionDiff k α).hom c = 0 := by
        change ((resolutionComplex k α).d 1 0).hom c = 0 at hc
        rwa [resolutionComplex_d_one_zero] at hc
      have hc0 : c = 0 := resolutionDiff_injective k α (hc'.trans (map_zero _).symm)
      exact ⟨0, by simp [hc0]⟩
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
      exact HomologicalComplex.ExactAt.of_isZero (Limits.isZero_zero _)

/-- The canonical length-$1$ projective resolution of the trivial representation
`Rep.trivial k (FreeGroup α) k`. -/
noncomputable def resolution (k α : Type u) [CommRing k] :
    ProjectiveResolution (Rep.trivial k (FreeGroup α) k) where
  complex := resolutionComplex k α
  projective
    | 0 => inferInstanceAs <| Projective (Rep.leftRegular k (FreeGroup α))
    | 1 => (inferInstance : Projective (Rep.free k (FreeGroup α) α))
    | _ + 2 => Limits.IsZero.projective (Limits.isZero_zero _)
  π := resolutionπ k α
  quasiIso := resolution_quasiIso k α

/-- The underlying chain complex of `FreeGroup.resolution k α` is
`FreeGroup.resolutionComplex k α`. -/
@[simp]
theorem resolution_complex (k α : Type u) [CommRing k] :
    (resolution k α).complex = resolutionComplex k α := by
  rw [resolution]

/-- **Free Group Cohomology Vanishing**: for any commutative ring $k$, alphabet $\alpha$,
representation $A \in \mathrm{Rep}_k(\mathrm{FreeGroup}\,\alpha)$, and $n \in \mathbb{N}$,
$H^{n+2}(\mathrm{FreeGroup}\,\alpha, A) = 0$. -/
theorem isZero_groupCohomology_add_two {k α : Type u} [CommRing k]
    (A : Rep.{u} k (FreeGroup α)) (n : ℕ) :
    Limits.IsZero (groupCohomology A (n + 2)) := by
  refine Limits.IsZero.of_iso ?_ (groupCohomologyIso A (n + 2) (resolution k α))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
  refine ShortComplex.exact_of_isZero_X₂ _ ?_
  rw [Limits.IsZero.iff_id_eq_zero]
  ext (x : (resolution k α).complex.X (n + 2) ⟶ A)
  have hzX : Limits.IsZero ((resolution k α).complex.X (n + 2)) := by
    rw [resolution_complex, resolutionComplex_X_add_two]
    exact Limits.isZero_zero _
  obtain rfl : x = 0 := hzX.eq_of_src _ _
  rfl

/-- **Free Group Cohomology Vanishing (Degree Bound Form)**: for any $d \ge 2$ and any
$A \in \mathrm{Rep}_k(\mathrm{FreeGroup}\,\alpha)$, $H^d(\mathrm{FreeGroup}\,\alpha, A) = 0$. -/
theorem isZero_groupCohomology_of_two_le {k α : Type u} [CommRing k]
    (A : Rep.{u} k (FreeGroup α)) {d : ℕ} (hd : 2 ≤ d) :
    Limits.IsZero (groupCohomology A d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact isZero_groupCohomology_add_two A n

end Resolution

end FreeGroup

/-! ### 2. Cohomological Dimension at Most One -/

namespace IsFreeGroup

/-- **Free Group Cohomology Vanishing for Arbitrary Free Groups**: for any group $G$ satisfying
`IsFreeGroup G`, any $A \in \mathrm{Rep}_k(G)$, and any $n \in \mathbb{N}$,
$H^{n+2}(G, A) = 0$. -/
theorem isZero_groupCohomology_add_two {k G : Type u} [CommRing k] [Group G] [IsFreeGroup G]
    (A : Rep.{u} k G) (n : ℕ) :
    Limits.IsZero (groupCohomology A (n + 2)) := by
  let e := IsFreeGroup.toFreeGroup G
  let B : Rep.{u} k (FreeGroup (IsFreeGroup.Generators G)) := Rep.res e.symm.toMonoidHom A
  have iso : groupCohomology A (n + 2) ≅ groupCohomology B (n + 2) :=
    groupCohomology.mapIso (A := B) (B := A) e (LinearEquiv.refl k A.V) (fun g ↦ by
      ext x
      simp [B]) (n + 2)
  exact (FreeGroup.isZero_groupCohomology_add_two B n).of_iso iso

/-- **Free Group Cohomology Vanishing for Arbitrary Free Groups (Degree Bound Form)**: for any
$d \ge 2$ and any $A \in \mathrm{Rep}_k(G)$ with `[IsFreeGroup G]`, $H^d(G, A) = 0$. -/
theorem isZero_groupCohomology_of_two_le {k G : Type u} [CommRing k] [Group G] [IsFreeGroup G]
    (A : Rep.{u} k G) {d : ℕ} (hd : 2 ≤ d) :
    Limits.IsZero (groupCohomology A d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact isZero_groupCohomology_add_two A n

end IsFreeGroup

/-! ### 3. Normalized 4-Cocycle Trivialization with Trivial Kernel Restriction -/

section FourCocycleTrivialization

private def mulCoboundary₃ {G M : Type*} [Mul G] [CommGroup M] (η : G → G → M)
    (x y z : G) : M :=
  η y z * (η (x * y) z)⁻¹ * η x (y * z) * (η x y)⁻¹

private def mulCoboundary₄ {G M : Type*} [Mul G] [CommGroup M] (ω : G → G → G → M)
    (x y z w : G) : M :=
  ω y z w * (ω (x * y) z w)⁻¹ * ω x (y * z) w * (ω x y (z * w))⁻¹ * ω x y z

private lemma mulCoboundary₄_mul {G M : Type*} [Mul G] [CommGroup M] (ω₁ ω₂ : G → G → G → M)
    (x y z w : G) :
    mulCoboundary₄ (fun a b c ↦ ω₁ a b c * ω₂ a b c) x y z w =
      mulCoboundary₄ ω₁ x y z w * mulCoboundary₄ ω₂ x y z w := by
  apply Additive.ofMul.injective
  simp only [mulCoboundary₄, ofMul_mul, ofMul_inv]
  abel

private lemma mulCoboundary₄_inv {G M : Type*} [Mul G] [CommGroup M] (ω : G → G → G → M)
    (x y z w : G) :
    mulCoboundary₄ (fun a b c ↦ (ω a b c)⁻¹) x y z w = (mulCoboundary₄ ω x y z w)⁻¹ := by
  apply Additive.ofMul.injective
  simp only [mulCoboundary₄, ofMul_mul, ofMul_inv]
  abel

private lemma mulCoboundary₄_mulCoboundary₃ {G M : Type*} [Semigroup G] [CommGroup M]
    (β : G → G → M) (x y z w : G) :
    mulCoboundary₄ (mulCoboundary₃ β) x y z w = 1 := by
  apply Additive.ofMul.injective
  simp only [mulCoboundary₄, mulCoboundary₃, mul_assoc, ofMul_mul, ofMul_inv, ofMul_one]
  abel

private lemma mulCoboundary₃_mul {G M : Type*} [Mul G] [CommGroup M] (η₁ η₂ : G → G → M)
    (x y z : G) :
    mulCoboundary₃ (fun a b ↦ η₁ a b * η₂ a b) x y z =
      mulCoboundary₃ η₁ x y z * mulCoboundary₃ η₂ x y z := by
  apply Additive.ofMul.injective
  simp only [mulCoboundary₃, ofMul_mul, ofMul_inv]
  abel

private lemma mulCoboundary₃_const {G M : Type*} [Mul G] [CommGroup M] (c : M) (x y z : G) :
    mulCoboundary₃ (fun _ _ ↦ c) x y z = 1 := by
  apply Additive.ofMul.injective
  simp only [mulCoboundary₃, ofMul_mul, ofMul_inv, ofMul_one]
  abel

private lemma mulCoboundary₃_normalized {G M : Type*} [Monoid G] [CommGroup M] {η : G → G → M}
    (h1L : ∀ y : G, η 1 y = 1) (h1R : ∀ x : G, η x 1 = 1) {x y z : G}
    (hxyz : x = 1 ∨ y = 1 ∨ z = 1) :
    mulCoboundary₃ η x y z = 1 := by
  rcases hxyz with rfl | rfl | rfl
  · simp [mulCoboundary₃, h1L]
  · simp [mulCoboundary₃, h1L, h1R]
  · simp [mulCoboundary₃, h1R]

private lemma exists_normalized_of_mulCoboundary₄_normalized {G M : Type*} [Monoid G] [CommGroup M]
    (ω₀ : G → G → G → M)
    (hnorm : ∀ x y z w : G, (x = 1 ∨ y = 1 ∨ z = 1 ∨ w = 1) → mulCoboundary₄ ω₀ x y z w = 1) :
    ∃ ω₁ : G → G → G → M,
      (∀ x y z : G, (x = 1 ∨ y = 1 ∨ z = 1) → ω₁ x y z = 1) ∧
      (∀ x y z w : G, mulCoboundary₄ ω₁ x y z w = mulCoboundary₄ ω₀ x y z w) := by
  let β : G → G → M := fun x y ↦ ω₀ 1 1 y * (ω₀ x 1 1)⁻¹
  let ω₁ : G → G → G → M := fun x y z ↦ ω₀ x y z * (mulCoboundary₃ β x y z)⁻¹
  have h111 : ω₀ 1 1 1 = 1 := by
    have h := congrArg Additive.ofMul (hnorm 1 1 1 1 (Or.inl rfl))
    apply Additive.ofMul.injective
    simp only [mulCoboundary₄, one_mul, ofMul_mul, ofMul_inv, ofMul_one] at h ⊢
    rw [← h]
    abel
  have h1yz : ∀ y z : G, ω₀ 1 y z = ω₀ 1 1 (y * z) * (ω₀ 1 1 y)⁻¹ := by
    intro y z
    have h := congrArg Additive.ofMul (hnorm 1 1 y z (Or.inl rfl))
    apply Additive.ofMul.injective
    simp only [mulCoboundary₄, one_mul, ofMul_mul, ofMul_inv, ofMul_one] at h ⊢
    exact sub_eq_zero.mp (by rw [← h]; abel)
  have hx1z : ∀ x z : G, ω₀ x 1 z = ω₀ 1 1 z * ω₀ x 1 1 := by
    intro x z
    have h := congrArg Additive.ofMul (hnorm x 1 1 z (Or.inr (Or.inl rfl)))
    apply Additive.ofMul.injective
    simp only [mulCoboundary₄, one_mul, mul_one, ofMul_mul, ofMul_inv, ofMul_one] at h ⊢
    exact (sub_eq_zero.mp (by rw [← h]; abel)).symm
  have hxy1 : ∀ x y : G, ω₀ x y 1 = ω₀ (x * y) 1 1 * (ω₀ y 1 1)⁻¹ := by
    intro x y
    have h := congrArg Additive.ofMul (hnorm x y 1 1 (Or.inr (Or.inr (Or.inr rfl))))
    apply Additive.ofMul.injective
    simp only [mulCoboundary₄, mul_one, ofMul_mul, ofMul_inv, ofMul_one] at h ⊢
    exact sub_eq_zero.mp (by rw [← h]; abel)
  refine ⟨ω₁, ?_, fun x y z w ↦ ?_⟩
  · intro x y z hxyz
    apply Additive.ofMul.injective
    rcases hxyz with rfl | rfl | rfl
    · simp only [ω₁, mulCoboundary₃, β, one_mul, h111, inv_one, mul_one, ofMul_mul, ofMul_inv,
        ofMul_one]
      rw [h1yz y z]
      simp only [ofMul_mul, ofMul_inv]
      abel
    · simp only [ω₁, mulCoboundary₃, β, one_mul, mul_one, h111, inv_one, ofMul_mul, ofMul_inv,
        ofMul_one]
      rw [hx1z x z]
      simp only [ofMul_mul]
      abel
    · simp only [ω₁, mulCoboundary₃, β, mul_one, h111, ofMul_mul, ofMul_inv, ofMul_one]
      rw [hxy1 x y]
      simp only [ofMul_mul, ofMul_inv]
      abel
  · rw [show ω₁ = fun a b c ↦ ω₀ a b c * (mulCoboundary₃ β a b c)⁻¹ from rfl,
      mulCoboundary₄_mul, mulCoboundary₄_inv, mulCoboundary₄_mulCoboundary₃, inv_one, mul_one]

private lemma d_trivial_two {k G M : Type u} [CommRing k] [Group G] [CommGroup M]
    [Module k (Additive M)] (f : (Fin 2 → G) → Additive M) (g : Fin 3 → G) :
    (_root_.inhomogeneousCochains.d (Rep.trivial k G (Additive M)) 2 f) g =
      f ![g 1, g 2] - f ![g 0 * g 1, g 2] + f ![g 0, g 1 * g 2] - f ![g 0, g 1] := by
  rw [_root_.inhomogeneousCochains.d_hom_apply, Rep.trivial_ρ_apply, Fin.sum_univ_three]
  have hsucc : (fun i : Fin 2 ↦ g i.succ) = ![g 1, g 2] := by ext i; fin_cases i <;> rfl
  have h0 : Fin.contractNth (0 : Fin 3) (· * ·) g = ![g 0 * g 1, g 2] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth (1 : Fin 3) (· * ·) g = ![g 0, g 1 * g 2] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth (2 : Fin 3) (· * ·) g = ![g 0, g 1] := by ext i; fin_cases i <;> rfl
  rw [hsucc, h0, h1, h2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  abel

private lemma d_trivial_three {k G M : Type u} [CommRing k] [Group G] [CommGroup M]
    [Module k (Additive M)] (f : (Fin 3 → G) → Additive M) (g : Fin 4 → G) :
    (_root_.inhomogeneousCochains.d (Rep.trivial k G (Additive M)) 3 f) g =
      f ![g 1, g 2, g 3] - f ![g 0 * g 1, g 2, g 3] + f ![g 0, g 1 * g 2, g 3] -
        f ![g 0, g 1, g 2 * g 3] + f ![g 0, g 1, g 2] := by
  rw [_root_.inhomogeneousCochains.d_hom_apply, Rep.trivial_ρ_apply, Fin.sum_univ_four]
  have hsucc : (fun i : Fin 3 ↦ g i.succ) = ![g 1, g 2, g 3] := by ext i; fin_cases i <;> rfl
  have h0 : Fin.contractNth (0 : Fin 4) (· * ·) g = ![g 0 * g 1, g 2, g 3] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth (1 : Fin 4) (· * ·) g = ![g 0, g 1 * g 2, g 3] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth (2 : Fin 4) (· * ·) g = ![g 0, g 1, g 2 * g 3] := by
    ext i; fin_cases i <;> rfl
  have h3 : Fin.contractNth (3 : Fin 4) (· * ·) g = ![g 0, g 1, g 2] := by
    ext i; fin_cases i <;> rfl
  rw [hsucc, h0, h1, h2, h3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  norm_num
  abel

private lemma d_trivial_four {k G M : Type u} [CommRing k] [Group G] [CommGroup M]
    [Module k (Additive M)] (f : (Fin 4 → G) → Additive M) (g : Fin 5 → G) :
    (_root_.inhomogeneousCochains.d (Rep.trivial k G (Additive M)) 4 f) g =
      f ![g 1, g 2, g 3, g 4] - f ![g 0 * g 1, g 2, g 3, g 4] +
        f ![g 0, g 1 * g 2, g 3, g 4] - f ![g 0, g 1, g 2 * g 3, g 4] +
        f ![g 0, g 1, g 2, g 3 * g 4] - f ![g 0, g 1, g 2, g 3] := by
  rw [_root_.inhomogeneousCochains.d_hom_apply, Rep.trivial_ρ_apply, Fin.sum_univ_five]
  have hsucc : (fun i : Fin 4 ↦ g i.succ) = ![g 1, g 2, g 3, g 4] := by ext i; fin_cases i <;> rfl
  have h0 : Fin.contractNth (0 : Fin 5) (· * ·) g = ![g 0 * g 1, g 2, g 3, g 4] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth (1 : Fin 5) (· * ·) g = ![g 0, g 1 * g 2, g 3, g 4] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth (2 : Fin 5) (· * ·) g = ![g 0, g 1, g 2 * g 3, g 4] := by
    ext i; fin_cases i <;> rfl
  have h3 : Fin.contractNth (3 : Fin 5) (· * ·) g = ![g 0, g 1, g 2, g 3 * g 4] := by
    ext i; fin_cases i <;> rfl
  have h4 : Fin.contractNth (4 : Fin 5) (· * ·) g = ![g 0, g 1, g 2, g 3] := by
    ext i; fin_cases i <;> rfl
  rw [hsucc, h0, h1, h2, h3, h4]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl]
  norm_num
  abel

private lemma exists_coboundary_of_isZero_groupCohomology {k G M : Type u} [CommRing k] [Group G]
    [CommGroup M] [Module k (Additive M)] (m : ℕ)
    (hz : Limits.IsZero (groupCohomology (Rep.trivial k G (Additive M)) (m + 1)))
    (f : (Fin (m + 1) → G) → Additive M)
    (hf : _root_.inhomogeneousCochains.d (Rep.trivial k G (Additive M)) (m + 1) f = 0) :
    ∃ b : (Fin m → G) → Additive M,
      _root_.inhomogeneousCochains.d (Rep.trivial k G (Additive M)) m b = f := by
  let A := Rep.trivial k G (Additive M)
  have hex : ((groupCohomology.inhomogeneousCochains A).sc' m (m + 1) (m + 2)).Exact :=
    (HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 2)
      (CochainComplex.prev_nat_succ m) (by simp)).mp
      (((groupCohomology.inhomogeneousCochains A).exactAt_iff_isZero_homology (m + 1)).mpr hz)
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have hf' : ((groupCohomology.inhomogeneousCochains A).sc' m (m + 1) (m + 2)).g f = 0 := by
    change (groupCohomology.inhomogeneousCochains A).d (m + 1) (m + 2) f = 0
    rw [groupCohomology.inhomogeneousCochains.d_def]
    exact hf
  obtain ⟨b, hb⟩ := hex f hf'
  refine ⟨b, ?_⟩
  change (groupCohomology.inhomogeneousCochains A).d m (m + 1) b = f at hb
  rwa [groupCohomology.inhomogeneousCochains.d_def] at hb

private def uliftDownIntRingHom : ULift.{u} ℤ →+* ℤ where
  toFun := ULift.down
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma exists_normalized_threeCochain_coboundary {G M : Type u} {Q : Type uQ}
    [Group G] [IsFreeGroup G] [Group Q] [CommGroup M] (ρ : G →* Q) (π : Q → Q → Q → Q → M)
    (hπ_norm : ∀ q₁ q₂ q₃ q₄ : Q, (q₁ = 1 ∨ q₂ = 1 ∨ q₃ = 1 ∨ q₄ = 1) → π q₁ q₂ q₃ q₄ = 1)
    (hπ_cocycle : ∀ q₁ q₂ q₃ q₄ q₅ : Q,
      π q₂ q₃ q₄ q₅ * π q₁ (q₂ * q₃) q₄ q₅ * π q₁ q₂ q₃ (q₄ * q₅) =
        π (q₁ * q₂) q₃ q₄ q₅ * π q₁ q₂ (q₃ * q₄) q₅ * π q₁ q₂ q₃ q₄) :
    ∃ ω₁ : G → G → G → M,
      (∀ x y z : G, (x = 1 ∨ y = 1 ∨ z = 1) → ω₁ x y z = 1) ∧
      (∀ x y z w : G, mulCoboundary₄ ω₁ x y z w = π (ρ x) (ρ y) (ρ z) (ρ w)) := by
  let instMod : Module (ULift.{u} ℤ) (Additive M) :=
    Module.compHom (Additive M) uliftDownIntRingHom
  let f₄ : (Fin 4 → G) → Additive M := fun g ↦
    Additive.ofMul (π (ρ (g 0)) (ρ (g 1)) (ρ (g 2)) (ρ (g 3)))
  have hf₄ :
      _root_.inhomogeneousCochains.d (Rep.trivial (ULift.{u} ℤ) G (Additive M)) 4 f₄ = 0 := by
    funext g
    change (_root_.inhomogeneousCochains.d (Rep.trivial (ULift.{u} ℤ) G (Additive M)) 4 f₄) g = 0
    rw [d_trivial_four]
    change Additive.ofMul (π (ρ (g 1)) (ρ (g 2)) (ρ (g 3)) (ρ (g 4))) -
        Additive.ofMul (π (ρ (g 0 * g 1)) (ρ (g 2)) (ρ (g 3)) (ρ (g 4))) +
        Additive.ofMul (π (ρ (g 0)) (ρ (g 1 * g 2)) (ρ (g 3)) (ρ (g 4))) -
        Additive.ofMul (π (ρ (g 0)) (ρ (g 1)) (ρ (g 2 * g 3)) (ρ (g 4))) +
        Additive.ofMul (π (ρ (g 0)) (ρ (g 1)) (ρ (g 2)) (ρ (g 3 * g 4))) -
        Additive.ofMul (π (ρ (g 0)) (ρ (g 1)) (ρ (g 2)) (ρ (g 3))) = 0
    have hcoc := congrArg Additive.ofMul
      (hπ_cocycle (ρ (g 0)) (ρ (g 1)) (ρ (g 2)) (ρ (g 3)) (ρ (g 4)))
    simp only [map_mul, ofMul_mul] at hcoc ⊢
    rw [← sub_eq_zero] at hcoc
    rw [← hcoc]
    abel
  obtain ⟨b₃, hb₃⟩ := exists_coboundary_of_isZero_groupCohomology 3
    (IsFreeGroup.isZero_groupCohomology_add_two (Rep.trivial (ULift.{u} ℤ) G (Additive M)) 2)
    f₄ hf₄
  let ω₀ : G → G → G → M := fun x y z ↦ Additive.toMul (b₃ ![x, y, z])
  have hω₀ : ∀ x y z w : G, mulCoboundary₄ ω₀ x y z w = π (ρ x) (ρ y) (ρ z) (ρ w) := by
    intro x y z w
    have hev := congrFun hb₃ ![x, y, z, w]
    rw [d_trivial_three] at hev
    change b₃ ![y, z, w] - b₃ ![x * y, z, w] + b₃ ![x, y * z, w] - b₃ ![x, y, z * w] +
        b₃ ![x, y, z] = Additive.ofMul (π (ρ x) (ρ y) (ρ z) (ρ w)) at hev
    apply Additive.ofMul.injective
    simp only [mulCoboundary₄, ofMul_mul, ofMul_inv]
    have hbv : ∀ a b c : G, Additive.ofMul (ω₀ a b c) = b₃ ![a, b, c] := fun _ _ _ ↦ rfl
    rw [hbv, hbv, hbv, hbv, hbv, ← hev]
    abel
  have hω₀_norm : ∀ x y z w : G, (x = 1 ∨ y = 1 ∨ z = 1 ∨ w = 1) →
      mulCoboundary₄ ω₀ x y z w = 1 := by
    intro x y z w hxyzw
    rw [hω₀]
    apply hπ_norm
    rcases hxyzw with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨ω₁, hω₁_norm, hω₁_cob⟩ := exists_normalized_of_mulCoboundary₄_normalized ω₀ hω₀_norm
  exact ⟨ω₁, hω₁_norm, fun x y z w ↦ (hω₁_cob x y z w).trans (hω₀ x y z w)⟩

private lemma exists_normalized_twoCochain_ker {G M : Type u} {Q : Type uQ}
    [Group G] [IsFreeGroup G] [Group Q] [CommGroup M] (ρ : G →* Q) (ω₁ : G → G → G → M)
    (hω₁_norm : ∀ x y z : G, (x = 1 ∨ y = 1 ∨ z = 1) → ω₁ x y z = 1)
    (hω₁_ker : ∀ k₁ k₂ k₃ k₄ : ρ.ker, mulCoboundary₄ ω₁ k₁ k₂ k₃ k₄ = 1) :
    ∃ η : ρ.ker → ρ.ker → M,
      (∀ y : ρ.ker, η 1 y = 1) ∧
      (∀ x : ρ.ker, η x 1 = 1) ∧
      (∀ k₁ k₂ k₃ : ρ.ker, mulCoboundary₃ η k₁ k₂ k₃ = ω₁ k₁ k₂ k₃) := by
  let instMod : Module (ULift.{u} ℤ) (Additive M) :=
    Module.compHom (Additive M) uliftDownIntRingHom
  let f₃ : (Fin 3 → ρ.ker) → Additive M := fun k ↦ Additive.ofMul (ω₁ (k 0) (k 1) (k 2))
  have hf₃ :
      _root_.inhomogeneousCochains.d (Rep.trivial (ULift.{u} ℤ) ρ.ker (Additive M)) 3 f₃ = 0 := by
    funext k
    change
      (_root_.inhomogeneousCochains.d (Rep.trivial (ULift.{u} ℤ) ρ.ker (Additive M)) 3 f₃) k = 0
    rw [d_trivial_three]
    change Additive.ofMul (ω₁ (k 1 : G) (k 2 : G) (k 3 : G)) -
        Additive.ofMul (ω₁ ((k 0 : G) * (k 1 : G)) (k 2 : G) (k 3 : G)) +
        Additive.ofMul (ω₁ (k 0 : G) ((k 1 : G) * (k 2 : G)) (k 3 : G)) -
        Additive.ofMul (ω₁ (k 0 : G) (k 1 : G) ((k 2 : G) * (k 3 : G))) +
        Additive.ofMul (ω₁ (k 0 : G) (k 1 : G) (k 2 : G)) = 0
    have hk4 := congrArg Additive.ofMul (hω₁_ker (k 0) (k 1) (k 2) (k 3))
    simp only [mulCoboundary₄, ofMul_mul, ofMul_inv, ofMul_one] at hk4
    rw [← hk4]
    abel
  obtain ⟨b₂, hb₂⟩ := exists_coboundary_of_isZero_groupCohomology 2
    (IsFreeGroup.isZero_groupCohomology_add_two (Rep.trivial (ULift.{u} ℤ) ρ.ker (Additive M)) 1)
    f₃ hf₃
  let η₀ : ρ.ker → ρ.ker → M := fun x y ↦ Additive.toMul (b₂ ![x, y])
  have hη₀ : ∀ k₁ k₂ k₃ : ρ.ker, mulCoboundary₃ η₀ k₁ k₂ k₃ = ω₁ k₁ k₂ k₃ := by
    intro k₁ k₂ k₃
    have hev := congrFun hb₂ ![k₁, k₂, k₃]
    rw [d_trivial_two] at hev
    change b₂ ![k₂, k₃] - b₂ ![k₁ * k₂, k₃] + b₂ ![k₁, k₂ * k₃] - b₂ ![k₁, k₂] =
        Additive.ofMul (ω₁ k₁ k₂ k₃) at hev
    apply Additive.ofMul.injective
    simp only [mulCoboundary₃, ofMul_mul, ofMul_inv]
    have hbv : ∀ a b : ρ.ker, Additive.ofMul (η₀ a b) = b₂ ![a, b] := fun _ _ ↦ rfl
    rw [hbv, hbv, hbv, hbv, ← hev]
    abel
  let η : ρ.ker → ρ.ker → M := fun x y ↦ η₀ x y * (η₀ 1 1)⁻¹
  refine ⟨η, ?_, ?_, ?_⟩
  · intro y
    have h := hη₀ 1 1 y
    simp only [OneMemClass.coe_one] at h
    rw [hω₁_norm 1 1 y (Or.inl rfl)] at h
    simp only [mulCoboundary₃, one_mul, mul_inv_cancel, one_mul] at h
    dsimp only [η]
    rw [h]
  · intro x
    have h := hη₀ x 1 1
    simp only [OneMemClass.coe_one] at h
    rw [hω₁_norm x 1 1 (Or.inr (Or.inl rfl))] at h
    simp only [mulCoboundary₃, mul_one, inv_mul_cancel_right] at h
    dsimp only [η]
    rw [mul_inv_eq_one]
    exact (mul_inv_eq_one.mp h).symm
  · intro k₁ k₂ k₃
    rw [show η = fun x y ↦ η₀ x y * (η₀ 1 1)⁻¹ from rfl, mulCoboundary₃_mul,
      mulCoboundary₃_const, mul_one, hη₀]

private lemma exists_normalized_coboundary_ker_eq_one_sameUniv {G M : Type u} {Q : Type uQ}
    [Group G] [IsFreeGroup G] [Group Q] [CommGroup M] (ρ : G →* Q) (π : Q → Q → Q → Q → M)
    (hπ_norm : ∀ q₁ q₂ q₃ q₄ : Q, (q₁ = 1 ∨ q₂ = 1 ∨ q₃ = 1 ∨ q₄ = 1) → π q₁ q₂ q₃ q₄ = 1)
    (hπ_cocycle : ∀ q₁ q₂ q₃ q₄ q₅ : Q,
      π q₂ q₃ q₄ q₅ * π q₁ (q₂ * q₃) q₄ q₅ * π q₁ q₂ q₃ (q₄ * q₅) =
        π (q₁ * q₂) q₃ q₄ q₅ * π q₁ q₂ (q₃ * q₄) q₅ * π q₁ q₂ q₃ q₄) :
    ∃ ω : G → G → G → M,
      (∀ x y z : G, (x = 1 ∨ y = 1 ∨ z = 1) → ω x y z = 1) ∧
      (∀ x y z w : G,
        ω y z w * (ω (x * y) z w)⁻¹ * ω x (y * z) w * (ω x y (z * w))⁻¹ * ω x y z =
          π (ρ x) (ρ y) (ρ z) (ρ w)) ∧
      (∀ k₁ k₂ k₃ : ρ.ker, ω k₁ k₂ k₃ = 1) := by
  classical
  -- Step 1: trivialize the pulled-back 4-cocycle by a normalized 3-cochain `ω₁` on `G`.
  obtain ⟨ω₁, hω₁_norm, hω₁_cob⟩ :=
    exists_normalized_threeCochain_coboundary ρ π hπ_norm hπ_cocycle
  -- Step 2: on `ρ.ker`, `ω₁` is a normalized 3-cocycle, hence coboundary of a normalized `η`.
  have hω₁_ker : ∀ k₁ k₂ k₃ k₄ : ρ.ker, mulCoboundary₄ ω₁ k₁ k₂ k₃ k₄ = 1 := by
    intro k₁ k₂ k₃ k₄
    rw [hω₁_cob]
    simp [MonoidHom.mem_ker.mp k₁.2, MonoidHom.mem_ker.mp k₂.2,
      MonoidHom.mem_ker.mp k₃.2, MonoidHom.mem_ker.mp k₄.2, hπ_norm 1 1 1 1 (Or.inl rfl)]
  obtain ⟨η, hη1L, hη1R, hη⟩ := exists_normalized_twoCochain_ker ρ ω₁ hω₁_norm hω₁_ker
  -- Step 3: extend `η` by `1` outside `ρ.ker` and correct `ω₁` by `d² ηt`.
  let ηt : G → G → M := fun x y ↦
    if hx : x ∈ ρ.ker then if hy : y ∈ ρ.ker then η ⟨x, hx⟩ ⟨y, hy⟩ else 1 else 1
  have hηt1L : ∀ y : G, ηt 1 y = 1 := fun y ↦ by
    dsimp only [ηt]
    split_ifs with h1 hy
    · exact hη1L ⟨y, hy⟩
    · rfl
    · exact False.elim (h1 ρ.ker.one_mem)
  have hηt1R : ∀ x : G, ηt x 1 = 1 := fun x ↦ by
    dsimp only [ηt]
    split_ifs with hx h1
    · exact hη1R ⟨x, hx⟩
    · exact False.elim (h1 ρ.ker.one_mem)
    · rfl
  let ω : G → G → G → M := fun x y z ↦ ω₁ x y z * (mulCoboundary₃ ηt x y z)⁻¹
  refine ⟨ω, ?_, ?_, ?_⟩
  · intro x y z hxyz
    simp only [ω, hω₁_norm x y z hxyz, mulCoboundary₃_normalized hηt1L hηt1R hxyz, inv_one,
      mul_one]
  · intro x y z w
    change mulCoboundary₄ ω x y z w = π (ρ x) (ρ y) (ρ z) (ρ w)
    rw [show ω = fun a b c ↦ ω₁ a b c * (mulCoboundary₃ ηt a b c)⁻¹ from rfl,
      mulCoboundary₄_mul, mulCoboundary₄_inv, mulCoboundary₄_mulCoboundary₃, inv_one, mul_one,
      hω₁_cob]
  · intro k₁ k₂ k₃
    have hηt_ker : ∀ a b : ρ.ker, ηt (a : G) (b : G) = η a b := fun a b ↦ by
      dsimp only [ηt]
      split_ifs with ha hb
      · rfl
      · exact False.elim (hb b.2)
      · exact False.elim (ha a.2)
    have hk : mulCoboundary₃ ηt k₁ k₂ k₃ = mulCoboundary₃ η k₁ k₂ k₃ := by
      simp only [mulCoboundary₃, ← Subgroup.coe_mul, hηt_ker]
    simp only [ω, hk, hη k₁ k₂ k₃, mul_inv_cancel]

namespace IsFreeGroup

/-- **Normalized $4$-Cocycle Trivialization with Trivial Kernel Restriction**: for any free
group $G$ (`[IsFreeGroup G]`), homomorphism $\rho : G \to Q$, commutative group $M$, and
normalized $4$-cocycle $\pi : Q^4 \to M$, there exists a normalized $3$-cochain
$\omega : G^3 \to M$ whose coboundary is $\rho^*\pi$ and whose restriction to $\ker(\rho)$ is
identically $1$. -/
theorem exists_normalized_coboundary_ker_eq_one {G : Type uG} {M : Type uM} {Q : Type uQ}
    [Group G] [IsFreeGroup G] [Group Q] [CommGroup M] (ρ : G →* Q) (π : Q → Q → Q → Q → M)
    (hπ_norm : ∀ q₁ q₂ q₃ q₄ : Q, (q₁ = 1 ∨ q₂ = 1 ∨ q₃ = 1 ∨ q₄ = 1) → π q₁ q₂ q₃ q₄ = 1)
    (hπ_cocycle : ∀ q₁ q₂ q₃ q₄ q₅ : Q,
      π q₂ q₃ q₄ q₅ * π q₁ (q₂ * q₃) q₄ q₅ * π q₁ q₂ q₃ (q₄ * q₅) =
        π (q₁ * q₂) q₃ q₄ q₅ * π q₁ q₂ (q₃ * q₄) q₅ * π q₁ q₂ q₃ q₄) :
    ∃ ω : G → G → G → M,
      (∀ x y z : G, (x = 1 ∨ y = 1 ∨ z = 1) → ω x y z = 1) ∧
      (∀ x y z w : G,
        ω y z w * (ω (x * y) z w)⁻¹ * ω x (y * z) w * (ω x y (z * w))⁻¹ * ω x y z =
          π (ρ x) (ρ y) (ρ z) (ρ w)) ∧
      (∀ k₁ k₂ k₃ : ρ.ker, ω k₁ k₂ k₃ = 1) := by
  let eG : ULift.{uM} G ≃* G :=
    { toEquiv := Equiv.ulift
      map_mul' := fun _ _ ↦ rfl }
  let instFree : IsFreeGroup (ULift.{uM} G) := IsFreeGroup.ofMulEquiv eG.symm
  let ρ' : ULift.{uM} G →* Q := ρ.comp eG.toMonoidHom
  let π' : Q → Q → Q → Q → ULift.{uG} M := fun a b c d ↦ ULift.up (π a b c d)
  have hπ'_norm : ∀ q₁ q₂ q₃ q₄ : Q, (q₁ = 1 ∨ q₂ = 1 ∨ q₃ = 1 ∨ q₄ = 1) → π' q₁ q₂ q₃ q₄ = 1 :=
    fun q₁ q₂ q₃ q₄ h ↦ ULift.ext (hπ_norm q₁ q₂ q₃ q₄ h)
  have hπ'_cocycle : ∀ q₁ q₂ q₃ q₄ q₅ : Q,
      π' q₂ q₃ q₄ q₅ * π' q₁ (q₂ * q₃) q₄ q₅ * π' q₁ q₂ q₃ (q₄ * q₅) =
        π' (q₁ * q₂) q₃ q₄ q₅ * π' q₁ q₂ (q₃ * q₄) q₅ * π' q₁ q₂ q₃ q₄ :=
    fun q₁ q₂ q₃ q₄ q₅ ↦ ULift.ext (hπ_cocycle q₁ q₂ q₃ q₄ q₅)
  obtain ⟨ω', hω'_norm, hω'_cob, hω'_ker⟩ :=
    exists_normalized_coboundary_ker_eq_one_sameUniv ρ' π' hπ'_norm hπ'_cocycle
  refine ⟨fun x y z ↦ (ω' (ULift.up x) (ULift.up y) (ULift.up z)).down, ?_, ?_, ?_⟩
  · intro x y z hxyz
    have h' : ULift.up.{uM} x = 1 ∨ ULift.up.{uM} y = 1 ∨ ULift.up.{uM} z = 1 := by
      rcases hxyz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    exact congrArg ULift.down (hω'_norm _ _ _ h')
  · intro x y z w
    exact congrArg ULift.down (hω'_cob (ULift.up x) (ULift.up y) (ULift.up z) (ULift.up w))
  · intro k₁ k₂ k₃
    exact congrArg ULift.down
      (hω'_ker ⟨ULift.up k₁.1, k₁.2⟩ ⟨ULift.up k₂.1, k₂.2⟩ ⟨ULift.up k₃.1, k₃.2⟩)

end IsFreeGroup

namespace FreeGroup

/-- **Normalized $4$-Cocycle Trivialization with Trivial Kernel Restriction**: for any
homomorphism $\rho : \mathrm{FreeGroup}\,\alpha \to Q$, commutative group $M$, and normalized
$4$-cocycle $\pi : Q^4 \to M$, there exists a normalized $3$-cochain
$\omega : (\mathrm{FreeGroup}\,\alpha)^3 \to M$ whose coboundary is $\rho^*\pi$ and whose
restriction to $\ker(\rho)$ is identically $1$. -/
theorem exists_normalized_coboundary_ker_eq_one {α : Type uα} {M : Type uM} {Q : Type uQ}
    [Group Q] [CommGroup M] (ρ : FreeGroup α →* Q) (π : Q → Q → Q → Q → M)
    (hπ_norm : ∀ q₁ q₂ q₃ q₄ : Q, (q₁ = 1 ∨ q₂ = 1 ∨ q₃ = 1 ∨ q₄ = 1) → π q₁ q₂ q₃ q₄ = 1)
    (hπ_cocycle : ∀ q₁ q₂ q₃ q₄ q₅ : Q,
      π q₂ q₃ q₄ q₅ * π q₁ (q₂ * q₃) q₄ q₅ * π q₁ q₂ q₃ (q₄ * q₅) =
        π (q₁ * q₂) q₃ q₄ q₅ * π q₁ q₂ (q₃ * q₄) q₅ * π q₁ q₂ q₃ q₄) :
    ∃ ω : FreeGroup α → FreeGroup α → FreeGroup α → M,
      (∀ x y z : FreeGroup α, (x = 1 ∨ y = 1 ∨ z = 1) → ω x y z = 1) ∧
      (∀ x y z w : FreeGroup α,
        ω y z w * (ω (x * y) z w)⁻¹ * ω x (y * z) w * (ω x y (z * w))⁻¹ * ω x y z =
          π (ρ x) (ρ y) (ρ z) (ρ w)) ∧
      (∀ k₁ k₂ k₃ : ρ.ker, ω k₁ k₂ k₃ = 1) :=
  IsFreeGroup.exists_normalized_coboundary_ker_eq_one ρ π hπ_norm hπ_cocycle

end FreeGroup

end FourCocycleTrivialization

/-! ### 4. Schreier Kernel Rank for Finite Quotients -/

section SchreierRankKernel

namespace FreeGroup

private lemma index_ker_of_surjective {α : Type*} {Q : Type*} [Group Q]
    (ρ : FreeGroup α →* Q) (hρ : Function.Surjective ρ) :
    ρ.ker.index = Nat.card Q := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective ρ hρ]
  exact Nat.card_congr (Equiv.Set.univ Q)

private lemma finiteIndex_ker_of_surjective {α : Type*} {Q : Type*} [Group Q] [Finite Q]
    (ρ : FreeGroup α →* Q) (hρ : Function.Surjective ρ) :
    ρ.ker.FiniteIndex :=
  ⟨by rw [index_ker_of_surjective ρ hρ]; exact Finite.card_pos.ne'⟩

/-- **Schreier Kernel Rank for Surjective Homomorphisms onto Finite Groups**: for a surjective
homomorphism $\rho : \mathrm{FreeGroup}(\mathrm{Fin}\,n) \to Q$ onto a finite group $Q$ with
$1 \le n$, $\mathrm{rank}(\ker \rho) = |Q| (n - 1) + 1$. -/
theorem rank_ker_of_surjective_finite {n : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (ρ : FreeGroup (Fin n) →* Q) (hρ : Function.Surjective ρ) (hn : 1 ≤ n) :
    Group.rank ρ.ker = Nat.card Q * (n - 1) + 1 := by
  have hfin : ρ.ker.FiniteIndex := finiteIndex_ker_of_surjective ρ hρ
  have hpos : 1 ≤ Group.rank (FreeGroup (Fin n)) := by
    rw [FreeGroup.rank_eq_card, Nat.card_fin]
    exact hn
  rw [IsFreeGroup.rank_subgroup_eq_of_pos ρ.ker hpos, index_ker_of_surjective ρ hρ,
    FreeGroup.reducedRank_eq_card_sub_one, Nat.card_fin]

/-- Cardinality of canonical free generators of $\ker(\rho)$ for a surjective homomorphism
$\rho : \mathrm{FreeGroup}(\mathrm{Fin}\,n) \to Q$ onto a finite group $Q$ with $1 \le n$:
`Nat.card (IsFreeGroup.Generators ρ.ker) = Nat.card Q * (n - 1) + 1`. -/
theorem card_generators_ker_of_surjective_finite {n : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (ρ : FreeGroup (Fin n) →* Q) (hρ : Function.Surjective ρ) (hn : 1 ≤ n) :
    Nat.card (IsFreeGroup.Generators ρ.ker) = Nat.card Q * (n - 1) + 1 := by
  have hfin : ρ.ker.FiniteIndex := finiteIndex_ker_of_surjective ρ hρ
  rw [← IsFreeGroup.rank_eq_card_generators ρ.ker, rank_ker_of_surjective_finite ρ hρ hn]

/-- **Free-Group Identification of $\ker(\rho)$**: for any surjective homomorphism
$\rho : \mathrm{FreeGroup}(\mathrm{Fin}\,n) \to Q$ onto a finite group $Q$ with $1 \le n$,
$\ker(\rho)$ is isomorphic to $\mathrm{FreeGroup}(\mathrm{Fin}(|Q| (n - 1) + 1))$. -/
theorem kerMulEquivFreeGroupFin {n : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (ρ : FreeGroup (Fin n) →* Q) (hρ : Function.Surjective ρ) (hn : 1 ≤ n) :
    Nonempty (ρ.ker ≃* FreeGroup (Fin (Nat.card Q * (n - 1) + 1))) := by
  have hfin : ρ.ker.FiniteIndex := finiteIndex_ker_of_surjective ρ hρ
  have : Finite (IsFreeGroup.Generators ρ.ker) := IsFreeGroup.finite_generators
  have := Fintype.ofFinite (IsFreeGroup.Generators ρ.ker)
  have hcard : Fintype.card (IsFreeGroup.Generators ρ.ker) = Nat.card Q * (n - 1) + 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_generators_ker_of_surjective_finite ρ hρ hn
  exact ⟨(IsFreeGroup.toFreeGroup ρ.ker).trans
    (FreeGroup.freeGroupCongr (Fintype.equivFinOfCardEq hcard))⟩

end FreeGroup

end SchreierRankKernel

/-! ### 5. Sharpness and Explicit Evaluations -/

section NonVacuityWitnesses

namespace FreeGroup

/-- Sharpness on `FreeGroup (Fin 2)`: for the trivial representation
`A = Rep.trivial ℤ (FreeGroup (Fin 2)) ℤ`, $H^2(F_2, \mathbb{Z}) = 0$, whereas
$H^1(F_2, \mathbb{Z}) \neq 0$. -/
theorem not_isZero_groupCohomology_one_finTwo :
    Limits.IsZero (groupCohomology (Rep.trivial ℤ (FreeGroup (Fin 2)) ℤ) 2) ∧
      ¬ Limits.IsZero (groupCohomology (Rep.trivial ℤ (FreeGroup (Fin 2)) ℤ) 1) := by
  refine ⟨isZero_groupCohomology_add_two _ 0, fun hz ↦ ?_⟩
  let A := Rep.trivial ℤ (FreeGroup (Fin 2)) ℤ
  have hzHom : Limits.IsZero (ModuleCat.of ℤ (Additive (FreeGroup (Fin 2)) →+ ℤ)) :=
    hz.of_iso (groupCohomology.H1IsoOfIsTrivial A).symm
  have hsub : Subsingleton (Additive (FreeGroup (Fin 2)) →+ ℤ) :=
    ModuleCat.isZero_of_iff_subsingleton.mp hzHom
  let φ : Additive (FreeGroup (Fin 2)) →+ ℤ :=
    { toFun := fun x ↦ (FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ)) x.toMul).toAdd
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  have h0 : φ = 0 := Subsingleton.elim φ 0
  have hval := congrArg (fun f : Additive (FreeGroup (Fin 2)) →+ ℤ ↦
    f (Additive.ofMul (FreeGroup.of 0))) h0
  simp [φ] at hval

/-- Explicit evaluation combining normalized $4$-cocycle trivialization and Schreier kernel rank
on the parity epimorphism
$\rho : \mathrm{FreeGroup}(\mathrm{Fin}\,2) \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
with the nontrivial cup-power $4$-cocycle $\pi(a, b, c, d) = a b c d \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem exists_nontrivial_normalized_fourCocycle_trivialization_finTwo :
    let ρ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
      FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
    let π : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
        Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) :=
      fun a b c d ↦ Multiplicative.ofAdd (a.toAdd * b.toAdd * c.toAdd * d.toAdd)
    π (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) ≠ 1 ∧
      Group.rank ρ.ker = 3 ∧
      Nonempty (ρ.ker ≃* FreeGroup (Fin 3)) ∧
      ∃ ω : FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Multiplicative (ZMod 2),
        (∀ x y z, (x = 1 ∨ y = 1 ∨ z = 1) → ω x y z = 1) ∧
        (∀ x y z w, ω y z w * (ω (x * y) z w)⁻¹ * ω x (y * z) w *
          (ω x y (z * w))⁻¹ * ω x y z = π (ρ x) (ρ y) (ρ z) (ρ w)) ∧
        (∀ k₁ k₂ k₃ : ρ.ker, ω k₁ k₂ k₃ = 1) := by
  let ρ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
  let π : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
      Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) :=
    fun a b c d ↦ Multiplicative.ofAdd (a.toAdd * b.toAdd * c.toAdd * d.toAdd)
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hsurj : Function.Surjective ρ := by
    intro q
    rcases hz2 q.toAdd with hq | hq
    · refine ⟨1, ?_⟩
      apply Multiplicative.toAdd.injective
      simpa using hq.symm
    · refine ⟨FreeGroup.of 0, ?_⟩
      apply Multiplicative.toAdd.injective
      simpa [ρ] using hq.symm
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hrank : Group.rank ρ.ker = 3 := by
    simpa [hcard] using rank_ker_of_surjective_finite ρ hsurj (by decide)
  have hequiv : Nonempty (ρ.ker ≃* FreeGroup (Fin 3)) := by
    have h3 : Nat.card (Multiplicative (ZMod 2)) * (2 - 1) + 1 = 3 := by rw [hcard]
    exact h3 ▸ kerMulEquivFreeGroupFin ρ hsurj (by decide)
  have hnorm : ∀ q₁ q₂ q₃ q₄, (q₁ = 1 ∨ q₂ = 1 ∨ q₃ = 1 ∨ q₄ = 1) → π q₁ q₂ q₃ q₄ = 1 := by
    rintro q₁ q₂ q₃ q₄ (rfl | rfl | rfl | rfl) <;> simp [π]
  have hcoc : ∀ q₁ q₂ q₃ q₄ q₅,
      π q₂ q₃ q₄ q₅ * π q₁ (q₂ * q₃) q₄ q₅ * π q₁ q₂ q₃ (q₄ * q₅) =
        π (q₁ * q₂) q₃ q₄ q₅ * π q₁ q₂ (q₃ * q₄) q₅ * π q₁ q₂ q₃ q₄ := by
    intro q₁ q₂ q₃ q₄ q₅
    apply Multiplicative.toAdd.injective
    simp only [π, toAdd_mul, toAdd_ofAdd]
    ring
  have hne : π (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) ≠ 1 := by
    decide
  exact ⟨hne, hrank, hequiv, exists_normalized_coboundary_ker_eq_one ρ π hnorm hcoc⟩

end FreeGroup

end NonVacuityWitnesses
