module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.BCHM.ProjectiveLine
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.RelativePositivity
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import PaperLib.Meta.Megatheorem

import Mathlib.RingTheory.Polynomial.IrreducibleRing
import PaperLib.AlgebraicGeometry.MinimalModelProgram.CrepantModification
import PaperLib.AlgebraicGeometry.MinimalModelProgram.SemiampleContraction
import PaperLib.AlgebraicGeometry.Morphisms.Projective
import TauCeti.AlgebraicGeometry.CartierDivisor.Degree

/-!
# Birkar–Cascini–Hacon–McKernan (BCHM): Canonical Rings and Existence of Log Minimal Models

Canonical characteristic-zero `megatheorem` pillars and `@[megatheorem_corollary]` consequences for
the Birkar–Cascini–Hacon–McKernan (2010) theorems on the algebraic Minimal Model Program
(Birkar–Cascini–Hacon–McKernan 2010, *J. Amer. Math. Soc.* 23(2), 405–468):

1. **Canonical ring finite generation (`bchm_finiteType_canonicalRing`, BCHM Corollary 1.1.2)**:
   for any normal projective variety $X$ over a field $k$ of characteristic zero and any klt pair
   $(X, \Delta)$ with effective $\mathbb{Q}$-divisor boundary $\Delta \ge 0$, the graded log
   canonical ring
   $R(X, K_X + \Delta) = \bigoplus_{m \ge 0} H^0(X, \mathcal{O}_X(\lfloor m(K_X + \Delta) \rfloor))$
   is a finitely generated $k$-algebra.
2. **Existence of relative log minimal models (`bchm_exists_relLogMinimalModel`, BCHM Theorem 1.2(1)
   and Theorem 3.9.1)**: for any projective $k$-morphism $\pi : X \to U$ between normal projective
   varieties over a field $k$ of characteristic zero and any klt pair $(X, \Delta)$ such that
   $K_X + \Delta$ is $\pi$-pseudo-effective and either $\Delta$ is $\pi$-big or $K_X + \Delta$ is
   relatively $\mathbb{R}$-big over $\pi$, there exists a $\mathbb{Q}$-factorial klt relative log
   minimal model $\varphi : X \dashrightarrow Y$ over $U$ whose pushed-forward adjoint divisor
   $K_Y + \varphi_*\Delta$ is relatively $\mathbb{R}$-semiample over $\pi_Y : Y \to U$.
3. **Existence of absolute log minimal models (`bchm_exists_logMinimalModel`, BCHM Theorem 1.2(1)
   and Theorem 3.9.1)**: derived unconditionally as an `@[megatheorem_corollary]` theorem from
   `bchm_exists_relLogMinimalModel` by specializing to $U = \mathrm{Spec}\,k$.
4. **Existence of log canonical models (`bchm_exists_logCanonicalModel`, BCHM Theorem 1.2(2))**:
   derived unconditionally as an `@[megatheorem_corollary]` theorem from
   `bchm_exists_logMinimalModel` via semiample-and-big contraction and crepant-modification descent:
   for any klt pair $(X, \Delta)$ of log general type ($K_X + \Delta$ $\mathbb{R}$-big) on a normal
   projective variety over a field $k$ of characteristic zero, there exists a klt log canonical
   model $\psi : X \dashrightarrow Z$ on which $K_Z + \psi_*\Delta$ is $\mathbb{R}$-ample.

Complementing the megatheorem pillars, this module proves the unmarked (under standard Lean axioms)
dimension-$0$ absolute and relative base cases on $\mathrm{Spec}\,k$ (`bchm_baseCase_spec_self`,
`bchm_relBaseCase_spec_self`), relative non-pseudo-effectivity sharpness on
$\mathbb{P}^1_{\mathbb{Q}} \to \mathrm{Spec}\,\mathbb{Q}$
(`bchm_relSharpness_not_isRelRPseudoEffective_projectiveLine_rat`), verifies joint-hypothesis
non-degeneracy witnesses under standard Lean axioms on $\mathbb{P}^1_k$, and publicly re-exports
the `ProjectiveLineGeometry` API together with the $\mathbb{P}^1_k$ rational-boundary base case and
$\mathbb{P}^1_{\mathbb{Q}}$ hypothesis-sharpness counterexamples from
`PaperLib.AlgebraicGeometry.MinimalModelProgram.BCHM.ProjectiveLine`:
- dropping $\mathbb{Q}$-rationality of $\Delta$ in `bchm_finiteType_canonicalRing` fails even for a
  genuine klt pair $(\mathbb{P}^1_{\mathbb{Q}}, \Delta)$ with all boundary coefficients strictly in
  $(0, 1)$ and $K_{\mathbb{P}^1_{\mathbb{Q}}} + \Delta$ $\mathbb{R}$-ample;
- dropping $\mathbb{R}$-pseudo-effectivity of $K_X + \Delta$ in `bchm_exists_relLogMinimalModel`
  and `bchm_exists_logMinimalModel` fails for $(\mathbb{P}^1_{\mathbb{Q}}, 0)$, which is $1$-lc
  (hence klt) yet admits no nef canonical divisor.

## Main results

Inside `namespace PaperLib.AlgebraicGeometry.Birational`:

- `IsRelBigWeilDivisor`, `IsRelLogMinimalModel`: relative bigness of $\mathbb{R}$-Weil divisors
  and relative log minimal models over a base morphism $\pi : X \to U$.
- `bchm_finiteType_canonicalRing`, `bchm_exists_relLogMinimalModel`: canonical BCHM `megatheorem`
  pillars.
- `bchm_exists_logMinimalModel`, `bchm_exists_logCanonicalModel`,
  `bchm_finiteType_canonicalRing_zero`, `bchm_finiteType_canonicalRing_of_isEpsLogCanonical`,
  `bchm_exists_logMinimalModel_of_isRBig`, `bchm_exists_logMinimalModel_of_isBigWeilDivisor`,
  `bchm_exists_logMinimalModel_of_isRAmple_boundary`, `bchm_exists_logMinimalModel_of_nonneg`,
  `bchm_exists_logMinimalModel_of_isRLinearEquiv_nonneg`,
  `bchm_exists_logMinimalModel_of_isRNef_and_big`,
  `bchm_exists_logMinimalModel_of_isEpsLogCanonical`,
  `bchm_exists_logCanonicalModel_of_isEpsLogCanonical`,
  `bchm_exists_logMinimalModel_and_logCanonicalModel_of_isRBig`,
  `bchm_exists_logMinimalModel_and_finiteType_canonicalRing`:
  standard `@[megatheorem_corollary]` consequences.
- `bchm_baseCase_spec_self`, `bchm_relBaseCase_spec_self`,
  `bchm_relSharpness_not_isRelRPseudoEffective_projectiveLine_rat`: proved under standard Lean
  axioms (with the $\mathbb{P}^1$ geometry, base-case, and sharpness theorems
  `projectiveLineCanonicalDivisor`, `isCanonicalDivisor_projectiveLineCanonicalDivisor`,
  `isIso_of_isModification_projectiveLine`, `isEpsLogCanonical_projectiveLine_of_forall_le`,
  `isKlt_projectiveLine_of_forall_lt`, `bchm_baseCase_projectiveLine_rat_canonicalRing`,
  `bchm_sharpness_irrational_klt_canonicalRing_projectiveLine_rat`, and
  `bchm_sharpness_not_isRPseudoEffective_projectiveLine_rat` re-exported from
  `PaperLib.AlgebraicGeometry.MinimalModelProgram.BCHM.ProjectiveLine`).

## References

- C. Birkar, P. Cascini, C. D. Hacon, and J. McKernan, *Existence of minimal models for varieties
  of log general type*, J. Amer. Math. Soc. **23** (2010), no. 2, 405–468,
  DOI `10.1090/S0894-0347-09-00649-3`, MR 2601039, Zbl 1210.14019 (`arXiv:math/0610203`).
- J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge Tracts in
  Mathematics **134**, Cambridge University Press, 1998, DOI `10.1017/CBO9780511662560`.
- R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) **48**, Springer-Verlag, Berlin, 2004, DOI `10.1007/978-3-642-18808-4`.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace

universe u

namespace PaperLib.AlgebraicGeometry.Birational

noncomputable section

/-! ### Part 0: Relative Bigness and Relative Log Minimal Models -/

section RelativeDefinitions

/-- An $\mathbb{R}$-Weil divisor $D$ on an integral Noetherian scheme $X$ is **relatively big**
over a morphism $\pi : X \to S$ if every point $s \in S$ admits an affine open neighborhood
$U \subseteq S$ such that $D|_{\pi^{-1}(U)}$ is a big $\mathbb{R}$-Weil divisor whenever
$\pi^{-1}(U)$ is nonempty. -/
def IsRelBigWeilDivisor {X S : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (π : X ⟶ S) (D : SchemeRealWeilDivisor X) : Prop :=
  ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
    ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsBigWeilDivisor

/-- Definitional unfolding of `IsRelBigWeilDivisor`. -/
theorem isRelBigWeilDivisor_def {X S : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (π : X ⟶ S) (D : SchemeRealWeilDivisor X) :
    IsRelBigWeilDivisor π D =
      (∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
        ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsBigWeilDivisor) := by rfl

/-- Characterization of `IsRelBigWeilDivisor`. -/
@[grind =] theorem isRelBigWeilDivisor_iff {X S : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    {π : X ⟶ S} {D : SchemeRealWeilDivisor X} :
    IsRelBigWeilDivisor π D ↔
      ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
        ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsBigWeilDivisor := Iff.rfl

private def comapOpenImmersionBCHM {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (D : SchemeRealWeilDivisor X) : SchemeRealWeilDivisor Y :=
  Finsupp.comapDomain (fun y : CodimensionOnePoint Y ↦
    (⟨j y.1, (coheight_eq_of_isOpenImmersion j).trans y.2⟩ : CodimensionOnePoint X)) D
    (Function.Injective.injOn fun _ _ h ↦
      Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val h)))

section ComapBCHM
variable {Y X : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsIntegral X] [IsNoetherian X]

private lemma comapOpenImmersionBCHM_toRealWeilDivisor_cartier (j : Y ⟶ X) [IsOpenImmersion j]
    [IsDominant j] (C : Scheme.CartierDivisor X) :
    comapOpenImmersionBCHM j (WeilDivisor.toRealWeilDivisor C.toWeilDivisor) =
      WeilDivisor.toRealWeilDivisor (Scheme.CartierDivisor.pullback j C).toWeilDivisor := by
  ext y
  let x : CodimensionOnePoint X := ⟨j y.1, (coheight_eq_of_isOpenImmersion j).trans y.2⟩
  change (WeilDivisor.toRealWeilDivisor C.toWeilDivisor) x = _
  rw [WeilDivisor.toRealWeilDivisor_apply, WeilDivisor.toRealWeilDivisor_apply]; congr 1
  obtain ⟨g, hg⟩ := C.exists_isLocalEquationAt (j y.1)
  obtain ⟨U, hyU, hU⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg
  obtain ⟨W, hyW, hW⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp (hg.pullback j)
  have : Nonempty U := ⟨⟨j y.1, hyU⟩⟩; have : Nonempty W := ⟨⟨y.1, hyW⟩⟩
  change WeilDivisor.coeff C.toWeilDivisor x =
    WeilDivisor.coeff (Scheme.CartierDivisor.pullback j C).toWeilDivisor y
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord C x hyU g hU,
    Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ y hyW _ hW]
  exact (Scheme.ord_functionFieldMap j (g : X.functionField) y.1).symm

private lemma comapOpenImmersionBCHM_isRLinearEquiv (j : Y ⟶ X) [IsOpenImmersion j]
    {D₁ D₂ : SchemeRealWeilDivisor X} (h : D₁.IsRLinearEquiv D₂) :
    (comapOpenImmersionBCHM j D₁).IsRLinearEquiv (comapOpenImmersionBCHM j D₂) := by
  rw [SchemeRealWeilDivisor.isRLinearEquiv_iff] at h ⊢
  rw [show comapOpenImmersionBCHM j D₁ - comapOpenImmersionBCHM j D₂ =
    comapOpenImmersionBCHM j (D₁ - D₂) by ext y; rfl]
  have : IsDominant j := isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion j)
  refine Submodule.span_induction
    (p := fun z _ ↦ comapOpenImmersionBCHM j z ∈ SchemeRealWeilDivisor.principalSpan (X := Y))
    ?_ (by convert Submodule.zero_mem _; ext y; rfl)
    (fun _ _ _ _ ha hb ↦ by convert Submodule.add_mem _ ha hb using 1; ext y; rfl)
    (fun r _ _ ha ↦ by convert Submodule.smul_mem _ r ha using 1; ext y; rfl) h
  rintro _ ⟨g, rfl⟩
  have hpr : comapOpenImmersionBCHM j
      (WeilDivisor.toRealWeilDivisor ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g)) =
      WeilDivisor.toRealWeilDivisor ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor
        (Additive.ofMul (Units.map j.functionFieldMap.hom.toMonoidHom (Additive.toMul g)))) := by
    ext y
    let x : CodimensionOnePoint X := ⟨j y.1, (coheight_eq_of_isOpenImmersion j).trans y.2⟩
    change (WeilDivisor.toRealWeilDivisor
      ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g)) x = _
    simp only [WeilDivisor.toRealWeilDivisor_apply, Int.cast_inj]
    change WeilDivisor.coeff _ x = WeilDivisor.coeff _ y
    simp only [WeilDivisor.OrderSystem.coeff_principalDivisor,
      WeilDivisor.OrderSystem.ofScheme_ord, SchemeWeilDivisor.orderAt_apply,
      toMul_ofMul, Units.coe_map]
    exact (Scheme.ord_functionFieldMap j
      ((Additive.toMul g : X.functionFieldˣ) : X.functionField) y.1).symm
  rw [hpr]; exact Submodule.subset_span ⟨_, rfl⟩

private lemma comapOpenImmersionBCHM_isRAmple (j : Y ⟶ X) [IsOpenImmersion j]
    {D : SchemeRealWeilDivisor X} (hD : D.IsRAmple) : (comapOpenImmersionBCHM j D).IsRAmple := by
  have : IsDominant j := isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion j)
  obtain ⟨n, hn, c, A, hc, hA, hlin⟩ := hD
  refine ⟨n, hn, c, fun i ↦ Scheme.CartierDivisor.pullback j (A i), hc, fun i ↦ by
    dsimp only; rw [← Scheme.CartierDivisor.toLineBundleClass_pullback]
    exact (hA i).pullback_of_isOpenImmersion j, ?_⟩
  have hadd : ∀ D₁ D₂, comapOpenImmersionBCHM j (D₁ + D₂) =
      comapOpenImmersionBCHM j D₁ + comapOpenImmersionBCHM j D₂ := fun _ _ ↦ by ext y; rfl
  have hsmul : ∀ (r : ℝ) D, comapOpenImmersionBCHM j (r • D) =
      r • comapOpenImmersionBCHM j D := fun _ _ ↦ by ext y; rfl
  have hsum : ∀ s : Finset (Fin n), comapOpenImmersionBCHM j
      (∑ i ∈ s, c i • WeilDivisor.toRealWeilDivisor (A i).toWeilDivisor) =
      ∑ i ∈ s, c i • WeilDivisor.toRealWeilDivisor
        (Scheme.CartierDivisor.pullback j (A i)).toWeilDivisor := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; ext y; rfl
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, hadd, hsmul, ih,
        comapOpenImmersionBCHM_toRealWeilDivisor_cartier j (A a)]
  exact hsum Finset.univ ▸ comapOpenImmersionBCHM_isRLinearEquiv j hlin

private lemma comapOpenImmersionBCHM_isBigWeilDivisor (j : Y ⟶ X) [IsOpenImmersion j]
    {D : SchemeRealWeilDivisor X} (hD : D.IsBigWeilDivisor) :
    (comapOpenImmersionBCHM j D).IsBigWeilDivisor := by
  obtain ⟨A, E, hA, hE, hlin⟩ := hD
  exact ⟨comapOpenImmersionBCHM j A, comapOpenImmersionBCHM j E,
    comapOpenImmersionBCHM_isRAmple j hA, fun y ↦ hE _,
    (show comapOpenImmersionBCHM j (A + E) =
      comapOpenImmersionBCHM j A + comapOpenImmersionBCHM j E by ext y; rfl) ▸
      comapOpenImmersionBCHM_isRLinearEquiv j hlin⟩

end ComapBCHM

/-- Over $\mathrm{Spec}\,k$, relative bigness of an $\mathbb{R}$-Weil divisor coincides with
absolute bigness. -/
theorem isRelBigWeilDivisor_over_spec_iff (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsNoetherian X] (D : SchemeRealWeilDivisor X) :
    IsRelBigWeilDivisor (X ↘ Spec (.of k)) D ↔ D.IsBigWeilDivisor := by
  have htop : have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩
      (D.restrict ⊤).IsBigWeilDivisor ↔ D.IsBigWeilDivisor := by
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩
    refine ⟨fun h ↦ ?_,
      fun h ↦ comapOpenImmersionBCHM_isBigWeilDivisor (⊤ : X.Opens).ι h⟩
    have hback : comapOpenImmersionBCHM X.topIso.inv (D.restrict ⊤) = D := by
      ext x; change D ⟨X.topIso.hom (X.topIso.inv x.1), _⟩ = D x
      exact congrArg D (Subtype.ext (congrArg (fun f : X ⟶ X ↦ f x.1) X.topIso.inv_hom_id))
    exact hback ▸ comapOpenImmersionBCHM_isBigWeilDivisor X.topIso.inv h
  have hiff : (∀ [Nonempty ((X ↘ Spec (.of k)) ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens))],
      (D.restrict ((X ↘ Spec (.of k)) ⁻¹ᵁ ⊤)).IsBigWeilDivisor) ↔
      D.IsBigWeilDivisor := by
    generalize hV : (X ↘ Spec (.of k)) ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) = V
    have hVtop : V = ⊤ := hV ▸ Scheme.Hom.preimage_top _; subst hVtop
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩
    exact ⟨fun h ↦ htop.mp h, fun h _ ↦ htop.mpr h⟩
  exact ⟨fun h ↦ by
    obtain ⟨U, hsU, -, hbig⟩ := h (⊥ : PrimeSpectrum k)
    have hU : U = ⊤ := top_unique fun x _ ↦ Subsingleton.elim (⊥ : PrimeSpectrum k) x ▸ hsU
    subst hU; exact hiff.mp hbig,
    fun h s ↦ ⟨⊤, Opens.mem_top s, isAffineOpen_top _, hiff.mpr h⟩⟩

section RelLogMinModel
variable (k : Type u) [Field k] {X Y U : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- A birational rational map $\varphi : X \dashrightarrow Y$ over a base $U$ (commuting with
$\pi : X \to U$ and $\pi_Y : Y \to U$) is a **relative log minimal model** of $(X, \Delta)$ over
$U$ if $K_X$ and $K_Y = \varphi_* K_X$ are canonical divisors over $k$, $\Delta \ge 0$, $Y$ is
$\mathbb{Q}$-factorial, $\varphi$ is a birational contraction, $K_Y + \varphi_*\Delta$ is
$\pi_Y$-nef, and strict negativity holds on common $k$-modifications. -/
def IsRelLogMinimalModel (π : X ⟶ U) (π_Y : Y ⟶ U) (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (φ : X ⤏ Y) [φ.IsBirational]
    (K_Y : SchemeWeilDivisor Y) : Prop :=
  φ.IsOver π π_Y ∧ K_X.IsCanonicalDivisor k ∧ K_Y.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    Scheme.IsQFactorial Y ∧ ∃ hφ : Scheme.RationalMap.IsBirationalContraction φ,
      (∀ y : CodimensionOnePoint Y, K_Y y = K_X (hφ.codimOneMap y)) ∧
      SchemeRealWeilDivisor.IsRelRNef π_Y (WeilDivisor.toRealWeilDivisor K_Y +
        SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
      SchemeWeilDivisor.IsNegativityOnCommonResolutions k K_X Δ φ hφ K_Y

/-- Definitional unfolding of `IsRelLogMinimalModel`. -/
theorem isRelLogMinimalModel_def (π : X ⟶ U) (π_Y : Y ⟶ U) (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (φ : X ⤏ Y) [φ.IsBirational] (K_Y : SchemeWeilDivisor Y) :
    IsRelLogMinimalModel k π π_Y K_X Δ φ K_Y =
      (φ.IsOver π π_Y ∧ K_X.IsCanonicalDivisor k ∧ K_Y.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
        Scheme.IsQFactorial Y ∧ ∃ hφ : Scheme.RationalMap.IsBirationalContraction φ,
          (∀ y : CodimensionOnePoint Y, K_Y y = K_X (hφ.codimOneMap y)) ∧
          SchemeRealWeilDivisor.IsRelRNef π_Y (WeilDivisor.toRealWeilDivisor K_Y +
            SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
          SchemeWeilDivisor.IsNegativityOnCommonResolutions k K_X Δ φ hφ K_Y) := by rfl

/-- Characterization of `IsRelLogMinimalModel`. -/
@[grind =] theorem isRelLogMinimalModel_iff (π : X ⟶ U) (π_Y : Y ⟶ U)
    (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X) (φ : X ⤏ Y) [φ.IsBirational]
    (K_Y : SchemeWeilDivisor Y) :
    IsRelLogMinimalModel k π π_Y K_X Δ φ K_Y ↔
      φ.IsOver π π_Y ∧ K_X.IsCanonicalDivisor k ∧ K_Y.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
        Scheme.IsQFactorial Y ∧ ∃ hφ : Scheme.RationalMap.IsBirationalContraction φ,
          (∀ y : CodimensionOnePoint Y, K_Y y = K_X (hφ.codimOneMap y)) ∧
          SchemeRealWeilDivisor.IsRelRNef π_Y (WeilDivisor.toRealWeilDivisor K_Y +
            SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
          SchemeWeilDivisor.IsNegativityOnCommonResolutions k K_X Δ φ hφ K_Y := Iff.rfl

/-- Over $\mathrm{Spec}\,k$, relative log minimal models coincide with absolute log minimal models.
-/
theorem isRelLogMinimalModel_over_spec_iff (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (φ : X ⤏ Y) [φ.IsBirational] (K_Y : SchemeWeilDivisor Y) :
    IsRelLogMinimalModel k (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) K_X Δ φ K_Y ↔
      SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y := by
  simp only [isRelLogMinimalModel_iff, SchemeWeilDivisor.isLogMinimalModel_iff,
    SchemeRealWeilDivisor.isRelRNef_over_spec_iff k]

end RelLogMinModel

end RelativeDefinitions

/-! ### Part 1: Canonical Characteristic-Zero BCHM Megatheorem Pillars -/

section Pillars

/-- **BCHM Finite Generation of Log Canonical Rings** (Birkar–Cascini–Hacon–McKernan 2010,
*J. Amer. Math. Soc.* 23(2), 405–468, Corollary 1.1.2): let $X$ be a normal projective variety
over a field $k$ of characteristic zero, $K_X$ a canonical divisor on $X$, and $\Delta$ an
effective $\mathbb{Q}$-Weil divisor on $X$ such that $(X, \Delta)$ is klt. Then the graded log
canonical ring
$R(X, K_X + \Delta) = \bigoplus_{m \ge 0} H^0(X, \mathcal{O}_X(\lfloor m(K_X + \Delta) \rfloor))$
is a finitely generated $k$-algebra. -/
megatheorem bchm_finiteType_canonicalRing (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsProjectiveOver k] (K_X : SchemeWeilDivisor X) (Δ : SchemeRatWeilDivisor X)
    (hklt : SchemeWeilDivisor.IsKlt k K_X (RatWeilDivisor.toRealWeilDivisor Δ)) :
    Algebra.FiniteType k
      (divisorSectionRing k
        (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ))

/-- **BCHM Existence of Relative Log Minimal Models and Relative Semiampleness**
(C. Birkar, P. Cascini, C. D. Hacon, and J. McKernan, *Existence of minimal models for varieties of
log general type*, *J. Amer. Math. Soc.* **23** (2010), no. 2, 405–468, Theorem 1.2(1) and
Theorem 3.9.1, DOI `10.1090/S0894-0347-09-00649-3`, MR 2601039, Zbl 1210.14019): let $\pi : X \to U$
be a projective $k$-morphism between normal projective varieties over a field $k$ of characteristic
zero, and let $(X, \Delta)$ be a klt pair such that $K_X + \Delta$ is $\pi$-pseudo-effective and
either $\Delta$ is $\pi$-big or $K_X + \Delta$ is relatively $\mathbb{R}$-big over $\pi$. Then
$(X, \Delta)$ admits a $\mathbb{Q}$-factorial klt relative log minimal model
$\varphi : X \dashrightarrow Y$ over $U$ (with projective $k$-morphism $\pi_Y : Y \to U$) whose
pushed-forward log canonical divisor $K_Y + \varphi_*\Delta$ is relatively $\mathbb{R}$-semiample
over $\pi_Y$. -/
megatheorem bchm_exists_relLogMinimalModel (k : Type u) [Field k] [CharZero k]
    (X U : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [Scheme.Over U (Spec (.of k))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [Scheme.IsProjectiveOver (X := X) k]
    [IsIntegral U] [IsNormalScheme U] [IsNoetherian U] [Scheme.IsProjectiveOver (X := U) k]
    (π : X ⟶ U) [π.IsOver (Spec (.of k))] [AlgebraicGeometry.IsProjective π]
    (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    (hpseff : SchemeRealWeilDivisor.IsRelRPseudoEffective π
      (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (hbig : IsRelBigWeilDivisor π Δ ∨
      SchemeRealWeilDivisor.IsRelRBig π (WeilDivisor.toRealWeilDivisor K_X + Δ)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k)
      (π_Y : Y ⟶ U) (_ : π_Y.IsOver (Spec (.of k))) (_ : AlgebraicGeometry.IsProjective π_Y)
      (φ : X ⤏ Y) (_ : φ.IsBirational) (_ : φ.IsOver π π_Y)
      (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
      IsRelLogMinimalModel k π π_Y K_X Δ φ K_Y ∧
      SchemeWeilDivisor.IsKlt k K_Y (SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
      SchemeRealWeilDivisor.IsRelRSemiample π_Y
        (WeilDivisor.toRealWeilDivisor K_Y +
          SchemeRealWeilDivisor.birationalPushforward φ hφ Δ)

/-- **BCHM Existence of Log Minimal Models and Semiampleness** (Birkar–Cascini–Hacon–McKernan
2010, *J. Amer. Math. Soc.* 23(2), 405–468, Theorem 1.2(1) and Theorem 3.9.1): let $X$ be a
normal projective variety over a field $k$ of characteristic zero, and let $(X, \Delta)$ be a klt
pair with $K_X + \Delta$ $\mathbb{R}$-pseudo-effective such that either $\Delta$ is big or
$K_X + \Delta$ is $\mathbb{R}$-big. Then $(X, \Delta)$ admits a $\mathbb{Q}$-factorial klt log
minimal model $\varphi : X \dashrightarrow Y$ over $k$ whose pushed-forward log canonical divisor
$K_Y + \varphi_*\Delta$ is $\mathbb{R}$-semiample. -/
@[megatheorem_corollary]
theorem bchm_exists_logMinimalModel (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsProjectiveOver k] (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    (hpseff : SchemeRealWeilDivisor.IsRPseudoEffective
      (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (hbig : SchemeRealWeilDivisor.IsBigWeilDivisor Δ ∨
      SchemeRealWeilDivisor.IsRBig (WeilDivisor.toRealWeilDivisor K_X + Δ)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
      (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
      (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
      SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y ∧
      SchemeWeilDivisor.IsKlt k K_Y (SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
      SchemeRealWeilDivisor.IsRSemiample
        (WeilDivisor.toRealWeilDivisor K_Y +
          SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) := by
  have hspec_id : (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k))
    simp [Algebra.algebraMap_self]
  have : AlgebraicGeometry.IsProjective (Spec (.of k) ↘ Spec (.of k)) :=
    hspec_id ▸ IsProjective.of_isIso (𝟙 (Spec (.of k)))
  have : (Spec (.of k)).IsProjectiveOver k :=
    (Scheme.isProjectiveOver_iff_isProjective k (Spec (.of k))).mpr inferInstance
  have : AlgebraicGeometry.IsProjective (X ↘ Spec (.of k)) :=
    (Scheme.isProjectiveOver_iff_isProjective k X).mp inferInstance
  have : (X ↘ Spec (.of k)).IsOver (Spec (.of k)) := ⟨by rw [hspec_id, Category.comp_id]⟩
  obtain ⟨Y, hOY, hIY, hNY, hNoY, hSY, hPY, π_Y, hπ_Y_over, _, φ, hBir, hφ_over, hφ, K_Y,
    hrelMM, hklt_Y, hsa_Y⟩ :=
    bchm_exists_relLogMinimalModel k X (Spec (.of k)) (X ↘ Spec (.of k)) K_X Δ hklt
      ((SchemeRealWeilDivisor.isRelRPseudoEffective_over_spec_iff k _).mpr hpseff)
      (hbig.imp (isRelBigWeilDivisor_over_spec_iff k Δ).mpr
        (SchemeRealWeilDivisor.isRelRBig_over_spec_iff k _).mpr)
  have hπ_Y_eq : π_Y = Y ↘ Spec (.of k) := by
    have hcomp := hπ_Y_over.comp_over; rwa [hspec_id, Category.comp_id] at hcomp
  subst hπ_Y_eq
  exact ⟨Y, hOY, hIY, hNY, hNoY, hSY, hPY, φ, hBir, hφ_over, hφ, K_Y,
    (isRelLogMinimalModel_over_spec_iff k K_X Δ φ K_Y).mp hrelMM, hklt_Y,
    (SchemeRealWeilDivisor.isRelRSemiample_over_spec_iff k _).mp hsa_Y⟩

/-- **BCHM Existence of Log Canonical Models** (Birkar–Cascini–Hacon–McKernan 2010,
*J. Amer. Math. Soc.* 23(2), 405–468, Theorem 1.2(2)): let $X$ be a normal projective variety over
a field $k$ of characteristic zero, and let $(X, \Delta)$ be a klt pair of log general type (i.e.
$K_X + \Delta$ is $\mathbb{R}$-big). Then $(X, \Delta)$ admits a klt log canonical model
$\psi : X \dashrightarrow Z$ over $k$ on which $K_Z + \psi_*\Delta$ is $\mathbb{R}$-ample. -/
@[megatheorem_corollary]
theorem bchm_exists_logCanonicalModel (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsProjectiveOver k] (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    (hbig : SchemeRealWeilDivisor.IsRBig (WeilDivisor.toRealWeilDivisor K_X + Δ)) :
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
      (_ : IsNoetherian Z) (_ : Z.IsSeparated) (_ : Z.IsProjectiveOver k) (ψ : X ⤏ Z)
      (_ : ψ.IsBirational) (_ : ψ.IsOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k)))
      (hψ : Scheme.RationalMap.IsBirationalContraction ψ) (K_Z : SchemeWeilDivisor Z),
      SchemeWeilDivisor.IsLogCanonicalModel k K_X Δ ψ K_Z ∧
      SchemeWeilDivisor.IsKlt k K_Z (SchemeRealWeilDivisor.birationalPushforward ψ hψ Δ) := by
  classical
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  obtain ⟨Y, _, _, _, _, _, _, φ, _, hφ_over, hφ, K_Y, hmm, hklt_Y, hsa_Y⟩ :=
    bchm_exists_logMinimalModel k X K_X Δ hklt hbig.isRPseudoEffective (Or.inr hbig)
  have ⟨_, _, _, _, _, _, hKY_eq, _, _⟩ := hmm
  let Δ_Y : SchemeRealWeilDivisor Y := SchemeRealWeilDivisor.birationalPushforward φ hφ Δ
  let D_Y : SchemeRealWeilDivisor Y := WeilDivisor.toRealWeilDivisor K_Y + Δ_Y
  have hDY_push : D_Y = SchemeRealWeilDivisor.birationalPushforward φ hφ
      (WeilDivisor.toRealWeilDivisor K_X + Δ) := by
    ext y
    simp only [D_Y, Δ_Y, map_add, Finsupp.coe_add, Pi.add_apply,
      SchemeRealWeilDivisor.birationalPushforward_apply, WeilDivisor.toRealWeilDivisor_apply,
      hKY_eq y]
  have hRC_DY : SchemeRealWeilDivisor.IsRCartier D_Y := hklt_Y.isRCartier k
  have hbig_DY : SchemeRealWeilDivisor.IsRBig D_Y := by
    rw [hDY_push]
    exact birationalPushforward_isRBig (k := k) hφ hbig (hDY_push ▸ hRC_DY)
  obtain ⟨Z, _, _, _, _, _, _, f, _, _, D_Z, hRC_Z, hDZ_amp, hpb_DZ⟩ :=
    exists_crepant_modification_isRAmple_of_isRSemiample_of_isRBig k Y D_Y hsa_Y hbig_DY
  let hf_bc : Scheme.RationalMap.IsBirationalContraction f.toRationalMap :=
    isBirationalContraction_toRationalMap_of_isModification f
  have hf_rat_over : f.toRationalMap.IsOver (Y ↘ Spec (.of k)) (Z ↘ Spec (.of k)) :=
    ⟨⟨f.toPartialMap, f.isOver_toPartialMap (CategoryTheory.comp_over f _), rfl⟩⟩
  let ψ : X ⤏ Z := φ.comp f.toRationalMap
  have hψ_over : ψ.IsOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k)) :=
    Scheme.RationalMap.isOver_comp φ hφ_over f.toRationalMap hf_rat_over
  let hψ : Scheme.RationalMap.IsBirationalContraction ψ :=
    isBirationalContraction_comp hφ hf_bc
  have hinj_f : Function.Injective hf_bc.codimOneMap := fun z₁ z₂ hz ↦ by
    have h1 := (codimOneMap_toRationalMap_of_isModification f z₁).2
    have h2 := (codimOneMap_toRationalMap_of_isModification f z₂).2
    exact Subtype.ext
      (h1.symm.trans ((congrArg (fun y : CodimensionOnePoint Y ↦ f y.1) hz).trans h2))
  let K_Z : SchemeWeilDivisor Z :=
    Finsupp.onFinset (K_Y.support.preimage hf_bc.codimOneMap hinj_f.injOn)
      (fun z ↦ K_Y (hf_bc.codimOneMap z))
      (fun z hz ↦ Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr hz))
  have hKZ_apply : ∀ z : CodimensionOnePoint Z, K_Z z = K_Y (hf_bc.codimOneMap z) :=
    fun _ ↦ rfl
  have hΔ_comp : SchemeRealWeilDivisor.birationalPushforward ψ hψ Δ =
      SchemeRealWeilDivisor.birationalPushforward f.toRationalMap hf_bc Δ_Y :=
    birationalPushforward_comp hφ hf_bc Δ
  have hDZ_eq : WeilDivisor.toRealWeilDivisor K_Z +
      SchemeRealWeilDivisor.birationalPushforward ψ hψ Δ = D_Z := by
    ext z
    rw [Finsupp.coe_add, Pi.add_apply, WeilDivisor.toRealWeilDivisor_apply, hKZ_apply,
      hΔ_comp, SchemeRealWeilDivisor.birationalPushforward_apply,
      ← pullbackRCartier_codimOneMap_of_isModification f hRC_Z z, hpb_DZ]
    simp only [D_Y, Finsupp.coe_add, Pi.add_apply, WeilDivisor.toRealWeilDivisor_apply]
  subst hDZ_eq
  refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ψ, inferInstance, hψ_over, hψ, K_Z,
    isLogCanonicalModel_of_logMinimalModel_and_crepant_modification hφ hmm f hKZ_apply
      hRC_Z hDZ_amp hpb_DZ, ?_⟩
  rw [hΔ_comp]
  have hRC_Z' : SchemeRealWeilDivisor.IsRCartier
      (WeilDivisor.toRealWeilDivisor K_Z +
        SchemeRealWeilDivisor.birationalPushforward f.toRationalMap hf_bc Δ_Y) := by
    rwa [← hΔ_comp]
  have hpb_DZ' : SchemeRealWeilDivisor.pullbackRCartier f
      (WeilDivisor.toRealWeilDivisor K_Z +
        SchemeRealWeilDivisor.birationalPushforward f.toRationalMap hf_bc Δ_Y) hRC_Z' = D_Y := by
    convert hpb_DZ using 2
    exact hΔ_comp.symm ▸ rfl
  exact isKlt_of_crepant_modification f hklt_Y hKZ_apply hRC_Z' hpb_DZ'

end Pillars

/-! ### Part 2: Standard `@[megatheorem_corollary]` Consequences of BCHM -/

section Corollaries

variable (k : Type u) [Field k] [CharZero k]
  (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
  [X.IsProjectiveOver k]

/-- **BCHM Corollary 1.1.1 (Pure Canonical Ring Finite Generation)**: for any klt normal projective
variety $X$ over a field $k$ of characteristic zero ($\Delta = 0$), the canonical ring
$R(X, K_X)$ is a finitely generated $k$-algebra. -/
@[megatheorem_corollary]
theorem bchm_finiteType_canonicalRing_zero (K_X : SchemeWeilDivisor X)
    (hklt : SchemeWeilDivisor.IsKlt k K_X 0) :
    Algebra.FiniteType k (divisorSectionRing k (WeilDivisor.toRealWeilDivisor K_X)) := by
  have hklt' : SchemeWeilDivisor.IsKlt k K_X
      (RatWeilDivisor.toRealWeilDivisor (0 : SchemeRatWeilDivisor X)) := by
    simpa [map_zero] using hklt
  have h0 : WeilDivisor.toRealWeilDivisor K_X +
      RatWeilDivisor.toRealWeilDivisor (0 : SchemeRatWeilDivisor X) =
      WeilDivisor.toRealWeilDivisor K_X := by
    rw [map_zero, add_zero]
  rw [← h0]
  exact bchm_finiteType_canonicalRing k X K_X 0 hklt'

/-- For any $\varepsilon > 0$ and any $\varepsilon$-lc projective pair $(X, \Delta)$ with
$\mathbb{Q}$-divisor boundary $\Delta$ in characteristic zero, the log canonical ring
$R(X, K_X + \Delta)$ is finitely generated over $k$. -/
@[megatheorem_corollary]
theorem bchm_finiteType_canonicalRing_of_isEpsLogCanonical {ε : ℝ} (hε : 0 < ε)
    (K_X : SchemeWeilDivisor X) (Δ : SchemeRatWeilDivisor X)
    (heps : SchemeWeilDivisor.IsEpsLogCanonical k ε K_X (RatWeilDivisor.toRealWeilDivisor Δ)) :
    Algebra.FiniteType k
      (divisorSectionRing k
        (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ)) :=
  bchm_finiteType_canonicalRing k X K_X Δ (heps.isKlt_of_pos k hε)

/-- Every klt projective pair $(X, \Delta)$ of log general type ($K_X + \Delta$ $\mathbb{R}$-big)
over a field of characteristic zero admits a $\mathbb{Q}$-factorial klt log minimal model with
$\mathbb{R}$-semiample log canonical divisor. -/
@[megatheorem_corollary]
theorem bchm_exists_logMinimalModel_of_isRBig (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    (hbig : SchemeRealWeilDivisor.IsRBig (WeilDivisor.toRealWeilDivisor K_X + Δ)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
      (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
      (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
      SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y ∧
      SchemeWeilDivisor.IsKlt k K_Y (SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
      SchemeRealWeilDivisor.IsRSemiample
        (WeilDivisor.toRealWeilDivisor K_Y +
          SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) :=
  bchm_exists_logMinimalModel k X K_X Δ hklt hbig.isRPseudoEffective (Or.inr hbig)

/-- Every klt projective pair $(X, \Delta)$ with big boundary $\Delta$ and
$\mathbb{R}$-pseudo-effective $K_X + \Delta$ in characteristic zero admits a $\mathbb{Q}$-factorial
klt log minimal model with $\mathbb{R}$-semiample log canonical divisor. -/
@[megatheorem_corollary]
theorem bchm_exists_logMinimalModel_of_isBigWeilDivisor (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    (hpseff : SchemeRealWeilDivisor.IsRPseudoEffective (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (hbigΔ : SchemeRealWeilDivisor.IsBigWeilDivisor Δ) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
      (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
      (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
      SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y ∧
      SchemeWeilDivisor.IsKlt k K_Y (SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
      SchemeRealWeilDivisor.IsRSemiample
        (WeilDivisor.toRealWeilDivisor K_Y +
          SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) :=
  bchm_exists_logMinimalModel k X K_X Δ hklt hpseff (Or.inl hbigΔ)

/-- Every klt projective pair $(X, \Delta)$ with $\mathbb{R}$-ample boundary $\Delta$ and
$\mathbb{R}$-pseudo-effective $K_X + \Delta$ in characteristic zero admits a $\mathbb{Q}$-factorial
klt log minimal model with $\mathbb{R}$-semiample log canonical divisor. -/
@[megatheorem_corollary]
theorem bchm_exists_logMinimalModel_of_isRAmple_boundary (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    (hpseff : SchemeRealWeilDivisor.IsRPseudoEffective (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (hampΔ : SchemeRealWeilDivisor.IsRAmple Δ) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
      (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
      (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
      SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y ∧
      SchemeWeilDivisor.IsKlt k K_Y (SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
      SchemeRealWeilDivisor.IsRSemiample
        (WeilDivisor.toRealWeilDivisor K_Y +
          SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) :=
  bchm_exists_logMinimalModel_of_isBigWeilDivisor k X K_X Δ hklt hpseff
    hampΔ.isRBig.isBigWeilDivisor

/-- If $(X, \Delta)$ is klt with big boundary $\Delta$ and $K_X + \Delta$ is $\mathbb{R}$-linearly
equivalent to an effective $\mathbb{R}$-divisor $E \ge 0$, then $(X, \Delta)$ admits a
$\mathbb{Q}$-factorial klt log minimal model with $\mathbb{R}$-semiample log canonical divisor. -/
@[megatheorem_corollary]
theorem bchm_exists_logMinimalModel_of_isRLinearEquiv_nonneg (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    {E : SchemeRealWeilDivisor X} (hE : 0 ≤ E)
    (hlin : SchemeRealWeilDivisor.IsRLinearEquiv (WeilDivisor.toRealWeilDivisor K_X + Δ) E)
    (hbigΔ : SchemeRealWeilDivisor.IsBigWeilDivisor Δ) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
      (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
      (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
      SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y ∧
      SchemeWeilDivisor.IsKlt k K_Y (SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
      SchemeRealWeilDivisor.IsRSemiample
        (WeilDivisor.toRealWeilDivisor K_Y +
          SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) := by
  have hRC_E : SchemeRealWeilDivisor.IsRCartier E := hlin.isRCartier_iff.mp (hklt.isRCartier k)
  have hpseff : SchemeRealWeilDivisor.IsRPseudoEffective
      (WeilDivisor.toRealWeilDivisor K_X + Δ) :=
    hlin.isRPseudoEffective_iff.mpr (hRC_E.isRPseudoEffective_of_nonneg hE)
  exact bchm_exists_logMinimalModel_of_isBigWeilDivisor k X K_X Δ hklt hpseff hbigΔ

/-- If $(X, \Delta)$ is klt with big boundary $\Delta$ and $K_X + \Delta \ge 0$ is effective, then
$(X, \Delta)$ admits a $\mathbb{Q}$-factorial klt log minimal model. -/
@[megatheorem_corollary]
theorem bchm_exists_logMinimalModel_of_nonneg (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    (heff : 0 ≤ WeilDivisor.toRealWeilDivisor K_X + Δ)
    (hbigΔ : SchemeRealWeilDivisor.IsBigWeilDivisor Δ) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
      (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
      (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
      SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y ∧
      SchemeWeilDivisor.IsKlt k K_Y (SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
      SchemeRealWeilDivisor.IsRSemiample
        (WeilDivisor.toRealWeilDivisor K_Y +
          SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) :=
  bchm_exists_logMinimalModel_of_isRLinearEquiv_nonneg k X K_X Δ hklt heff (.refl _) hbigΔ

/-- If $(X, \Delta)$ is klt, $K_X + \Delta$ is already $\mathbb{R}$-nef, and either $\Delta$ or
$K_X + \Delta$ is big, then $(X, \Delta)$ admits a $\mathbb{Q}$-factorial klt log minimal model
whose adjoint divisor is $\mathbb{R}$-semiample. -/
@[megatheorem_corollary]
theorem bchm_exists_logMinimalModel_of_isRNef_and_big (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    (hnef : SchemeRealWeilDivisor.IsRNef (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (hbig : SchemeRealWeilDivisor.IsBigWeilDivisor Δ ∨
      SchemeRealWeilDivisor.IsRBig (WeilDivisor.toRealWeilDivisor K_X + Δ)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
      (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
      (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
      SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y ∧
      SchemeWeilDivisor.IsKlt k K_Y (SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
      SchemeRealWeilDivisor.IsRSemiample
        (WeilDivisor.toRealWeilDivisor K_Y +
          SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) :=
  bchm_exists_logMinimalModel k X K_X Δ hklt hnef.isRPseudoEffective hbig

/-- Specialization of BCHM log minimal model existence to $\varepsilon$-lc pairs
($\varepsilon > 0$). -/
@[megatheorem_corollary]
theorem bchm_exists_logMinimalModel_of_isEpsLogCanonical {ε : ℝ} (hε : 0 < ε)
    (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (heps : SchemeWeilDivisor.IsEpsLogCanonical k ε K_X Δ)
    (hpseff : SchemeRealWeilDivisor.IsRPseudoEffective (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (hbig : SchemeRealWeilDivisor.IsBigWeilDivisor Δ ∨
      SchemeRealWeilDivisor.IsRBig (WeilDivisor.toRealWeilDivisor K_X + Δ)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
      (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
      (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
      SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y ∧
      SchemeWeilDivisor.IsKlt k K_Y (SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
      SchemeRealWeilDivisor.IsRSemiample
        (WeilDivisor.toRealWeilDivisor K_Y +
          SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) :=
  bchm_exists_logMinimalModel k X K_X Δ (heps.isKlt_of_pos k hε) hpseff hbig

/-- Specialization of BCHM log canonical model existence to $\varepsilon$-lc pairs
($\varepsilon > 0$) of log general type. -/
@[megatheorem_corollary]
theorem bchm_exists_logCanonicalModel_of_isEpsLogCanonical {ε : ℝ} (hε : 0 < ε)
    (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (heps : SchemeWeilDivisor.IsEpsLogCanonical k ε K_X Δ)
    (hbig : SchemeRealWeilDivisor.IsRBig (WeilDivisor.toRealWeilDivisor K_X + Δ)) :
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
      (_ : IsNoetherian Z) (_ : Z.IsSeparated) (_ : Z.IsProjectiveOver k) (ψ : X ⤏ Z)
      (_ : ψ.IsBirational) (_ : ψ.IsOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k)))
      (hψ : Scheme.RationalMap.IsBirationalContraction ψ) (K_Z : SchemeWeilDivisor Z),
      SchemeWeilDivisor.IsLogCanonicalModel k K_X Δ ψ K_Z ∧
      SchemeWeilDivisor.IsKlt k K_Z (SchemeRealWeilDivisor.birationalPushforward ψ hψ Δ) :=
  bchm_exists_logCanonicalModel k X K_X Δ (heps.isKlt_of_pos k hε) hbig

/-- Every klt projective pair $(X, \Delta)$ of log general type over a field of characteristic zero
simultaneously admits a $\mathbb{Q}$-factorial klt log minimal model (with $\mathbb{R}$-semiample
adjoint divisor) and a klt log canonical model. -/
@[megatheorem_corollary]
theorem bchm_exists_logMinimalModel_and_logCanonicalModel_of_isRBig (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    (hbig : SchemeRealWeilDivisor.IsRBig (WeilDivisor.toRealWeilDivisor K_X + Δ)) :
    (∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
        (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
        (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
        (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
        SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y ∧
        SchemeWeilDivisor.IsKlt k K_Y (SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
        SchemeRealWeilDivisor.IsRSemiample
          (WeilDivisor.toRealWeilDivisor K_Y +
            SchemeRealWeilDivisor.birationalPushforward φ hφ Δ)) ∧
    (∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
        (_ : IsNoetherian Z) (_ : Z.IsSeparated) (_ : Z.IsProjectiveOver k) (ψ : X ⤏ Z)
        (_ : ψ.IsBirational) (_ : ψ.IsOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k)))
        (hψ : Scheme.RationalMap.IsBirationalContraction ψ) (K_Z : SchemeWeilDivisor Z),
        SchemeWeilDivisor.IsLogCanonicalModel k K_X Δ ψ K_Z ∧
        SchemeWeilDivisor.IsKlt k K_Z (SchemeRealWeilDivisor.birationalPushforward ψ hψ Δ)) :=
  ⟨bchm_exists_logMinimalModel_of_isRBig k X K_X Δ hklt hbig,
   bchm_exists_logCanonicalModel k X K_X Δ hklt hbig⟩

/-- Full BCHM package for a klt $\mathbb{Q}$-pair $(X, \Delta)$ of log general type in
characteristic zero: simultaneous existence of a $\mathbb{Q}$-factorial klt log minimal model, a
klt log canonical model, and finite generation of the log canonical ring $R(X, K_X + \Delta)$. -/
@[megatheorem_corollary]
theorem bchm_exists_logMinimalModel_and_finiteType_canonicalRing (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRatWeilDivisor X)
    (hklt : SchemeWeilDivisor.IsKlt k K_X (RatWeilDivisor.toRealWeilDivisor Δ))
    (hbig : SchemeRealWeilDivisor.IsRBig
      (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ)) :
    (∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
        (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
        (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
        (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
        SchemeWeilDivisor.IsLogMinimalModel k K_X (RatWeilDivisor.toRealWeilDivisor Δ) φ K_Y ∧
        SchemeWeilDivisor.IsKlt k K_Y
          (SchemeRealWeilDivisor.birationalPushforward φ hφ
            (RatWeilDivisor.toRealWeilDivisor Δ)) ∧
        SchemeRealWeilDivisor.IsRSemiample
          (WeilDivisor.toRealWeilDivisor K_Y +
            SchemeRealWeilDivisor.birationalPushforward φ hφ
              (RatWeilDivisor.toRealWeilDivisor Δ))) ∧
    (∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
        (_ : IsNoetherian Z) (_ : Z.IsSeparated) (_ : Z.IsProjectiveOver k) (ψ : X ⤏ Z)
        (_ : ψ.IsBirational) (_ : ψ.IsOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k)))
        (hψ : Scheme.RationalMap.IsBirationalContraction ψ) (K_Z : SchemeWeilDivisor Z),
        SchemeWeilDivisor.IsLogCanonicalModel k K_X (RatWeilDivisor.toRealWeilDivisor Δ) ψ K_Z ∧
        SchemeWeilDivisor.IsKlt k K_Z
          (SchemeRealWeilDivisor.birationalPushforward ψ hψ
            (RatWeilDivisor.toRealWeilDivisor Δ))) ∧
    Algebra.FiniteType k
      (divisorSectionRing k
        (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ)) :=
  ⟨bchm_exists_logMinimalModel_of_isRBig k X K_X (RatWeilDivisor.toRealWeilDivisor Δ) hklt hbig,
   bchm_exists_logCanonicalModel k X K_X (RatWeilDivisor.toRealWeilDivisor Δ) hklt hbig,
   bchm_finiteType_canonicalRing k X K_X Δ hklt⟩

end Corollaries

/-! ### Part 3: Unmarked Base Cases (under standard Lean axioms) and Hypothesis-Sharpness
Counterexamples -/

section StandardAxiomsBaseCasesAndSharpness

section SpecSelfBaseCase

variable (k : Type u) [Field k]

private lemma isField_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (hA : IsField A)
    (e : A ≃+* B) : IsField B where
  exists_pair_ne := ⟨e 0, e 1, fun h ↦ by
    obtain ⟨x, y, hxy⟩ := hA.exists_pair_ne
    have h01 : (0 : A) ≠ 1 := fun h01 ↦ hxy (by
      have : Subsingleton A := subsingleton_of_zero_eq_one h01
      exact Subsingleton.elim x y)
    exact h01 (e.injective h)⟩
  mul_comm := mul_comm
  mul_inv_cancel {b} hb := by
    have ha : e.symm b ≠ 0 := fun h ↦ hb (by simpa using congrArg e h)
    obtain ⟨c, hc⟩ := hA.mul_inv_cancel ha
    refine ⟨e c, ?_⟩
    rw [← e.apply_symm_apply b, ← map_mul, hc, map_one]

private lemma isEmpty_codimensionOnePoint_spec_self :
    IsEmpty (CodimensionOnePoint (Spec (.of k))) := ⟨fun x ↦ by
  have hmax : IsMax (x.1 : Spec (.of k)) := fun y _ ↦ le_of_eq (Subsingleton.elim y x.1)
  have h0 : Order.coheight (x.1 : Spec (.of k)) = 0 := Order.coheight_eq_zero.mpr hmax
  exact absurd (h0.symm.trans x.2) (by decide)⟩

private lemma isField_stalk_spec_self (x : Spec (.of k)) :
    IsField ((Spec (.of k)).presheaf.stalk x) := by
  have : x.asIdeal.IsPrime := x.isPrime
  let e₁ : k ≃+* Localization.AtPrime x.asIdeal := RingEquiv.ofBijective
    (algebraMap k (Localization.AtPrime x.asIdeal))
    ⟨(algebraMap k _).injective, fun z ↦ by
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq x.asIdeal.primeCompl z
      have hs0 : (s : k) ≠ 0 := fun h0 ↦ s.2 (h0 ▸ Ideal.zero_mem _)
      refine ⟨a * (s : k)⁻¹, Eq.symm ?_⟩
      rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ hs0,
        mul_one]⟩
  let e₂ := (Spec.stalkIso (.of k) x).commRingCatIsoToRingEquiv.symm
  exact isField_of_ringEquiv (Field.toIsField k) (e₁.trans e₂)

private lemma isIso_of_isModification_spec_self {Y : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ Spec (.of k)) [IsModification f] : IsIso f := by
  have hstalk : ∀ y : Y, IsIso (f.stalkMap y) := fun y ↦ by
    let R := (Spec (.of k)).presheaf.stalk (f y)
    let S := Y.presheaf.stalk y
    have hR : IsField R := isField_stalk_spec_self k (f y)
    have : IsLocalHom (f.stalkMap y).hom := inferInstance
    refine (ConcreteCategory.isIso_iff_bijective (f.stalkMap y)).mpr ⟨fun a b hab ↦
      IsFractionRing.injective R (Spec (.of k)).functionField
        ((ConcreteCategory.bijective_of_isIso f.functionFieldMap).1
          ((f.functionFieldMap_algebraMap_stalk y a).trans
            (hab ▸ (f.functionFieldMap_algebraMap_stalk y b).symm))), fun b ↦ ?_⟩
    have hsurj : Function.Surjective (algebraMap R (Spec (.of k)).functionField) := fun z ↦ by
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) z
      obtain ⟨t, ht⟩ := hR.mul_inv_cancel (nonZeroDivisors.ne_zero s.2)
      refine ⟨a * t, Eq.symm ?_⟩
      rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, mul_assoc, mul_comm t, ht, mul_one]
    obtain ⟨a, ha⟩ := hsurj ((IsBirational.functionFieldRingEquiv f).symm
      (algebraMap S Y.functionField b))
    refine ⟨a, IsFractionRing.injective S Y.functionField ?_⟩
    rw [← f.functionFieldMap_algebraMap_stalk y a, ha]
    exact IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply f _
  have hsubY : Subsingleton Y := ⟨fun y₁ y₂ ↦ by
    have hgen : ∀ y : Y, y = genericPoint Y := fun y ↦ by
      have : IsIso (f.stalkMap y) := hstalk y
      have hS : IsField (Y.presheaf.stalk y) :=
        isField_of_ringEquiv (isField_stalk_spec_self k (f y))
          (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv
      have hmin : Order.coheight y = 0 := by
        have hdim0 : ringKrullDim (Y.presheaf.stalk y) = 0 := by
          let _ : Field (Y.presheaf.stalk y) := hS.toField
          exact ringKrullDim_eq_zero_of_isField hS
        rw [ringKrullDim_stalk_eq_coheight] at hdim0
        exact WithBot.coe_injective hdim0
      exact Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp hmin)
    rw [hgen y₁, hgen y₂]⟩
  exact (isIso_iff_isIso_stalkMap f).mpr ⟨(TopCat.isIso_iff_isHomeomorph f.base).mpr
    (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨f.continuous, f.isClosedMap,
      fun _ _ _ ↦ Subsingleton.elim _ _, f.surjective⟩), hstalk⟩

/-- **Base Case (under standard Lean axioms) 1 (Dimension $0$ on $\mathrm{Spec}\,k$)**: over any
field $k$, the zero divisor on $\mathrm{Spec}\,k$ is canonical, $(\mathrm{Spec}\,k, 0)$ is $1$-lc
(hence klt), $\mathrm{id}_{\mathrm{Spec}\,k}$ is both a $\mathbb{Q}$-factorial log minimal model
and a log canonical model, and $R(\mathrm{Spec}\,k, 0)$ is a finitely generated $k$-algebra. -/
theorem bchm_baseCase_spec_self :
    SchemeWeilDivisor.IsCanonicalDivisor k (0 : SchemeWeilDivisor (Spec (.of k))) ∧
    SchemeWeilDivisor.IsEpsLogCanonical k 1 (0 : SchemeWeilDivisor (Spec (.of k))) 0 ∧
    SchemeWeilDivisor.IsKlt k (0 : SchemeWeilDivisor (Spec (.of k))) 0 ∧
    SchemeWeilDivisor.IsLogMinimalModel k (0 : SchemeWeilDivisor (Spec (.of k))) 0
      (AlgebraicGeometry.Scheme.RationalMap.id (Spec (.of k))) 0 ∧
    SchemeWeilDivisor.IsLogCanonicalModel k (0 : SchemeWeilDivisor (Spec (.of k))) 0
      (AlgebraicGeometry.Scheme.RationalMap.id (Spec (.of k))) 0 ∧
    Algebra.FiniteType k (divisorSectionRing k (0 : SchemeRealWeilDivisor (Spec (.of k)))) := by
  have hspec_id : (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k))
    simp [Algebra.algebraMap_self]
  have : SmoothOfRelativeDimension 0 (Spec (.of k) ↘ Spec (.of k)) := by
    rw [hspec_id]; infer_instance
  have hsm : Smooth (Spec (.of k) ↘ Spec (.of k)) := inferInstance
  have hK : SchemeWeilDivisor.IsCanonicalDivisor k (0 : SchemeWeilDivisor (Spec (.of k))) := by
    rw [SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth]
    have hκ : AlgebraicGeometry.canonicalClass k (Spec (.of k)) = 1 :=
      AlgebraicGeometry.canonicalClass_eq_one_of_smoothOfRelativeDimension_zero k (Spec (.of k))
    rw [AlgebraicGeometry.canonicalClass_def, ← LineBundleClass.mk_trivial,
      LineBundleClass.mk_eq_mk_iff] at hκ
    exact ⟨SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme.symm ≪≫
      (InvertibleSheaf.trivialObjIsoUnit (Spec (.of k))).symm ≪≫ hκ.some.symm⟩
  have hQ : Scheme.IsQFactorial (Spec (.of k)) := fun D ↦ by
    have hD0 : WeilDivisor.toRatWeilDivisor D = 0 := by
      ext x; exact (isEmpty_codimensionOnePoint_spec_self k).elim x
    rw [hD0]; exact SchemeRatWeilDivisor.isQCartier_zero
  have heps : SchemeWeilDivisor.IsEpsLogCanonical k 1
      (0 : SchemeWeilDivisor (Spec (.of k))) 0 := by
    refine ⟨hK, le_rfl, hQ.isRCartier _, fun Y _ _ _ _ _ f _ _ K_Y _ y ↦ ?_⟩
    have : IsIso f := isIso_of_isModification_spec_self k f
    have hY : IsEmpty (CodimensionOnePoint Y) := ⟨fun w ↦
      (isEmpty_codimensionOnePoint_spec_self k).elim
        ⟨f w.1, (coheight_eq_of_isOpenImmersion f).trans w.2⟩⟩
    exact hY.elim y
  have hklt : SchemeWeilDivisor.IsKlt k (0 : SchemeWeilDivisor (Spec (.of k))) 0 :=
    heps.isKlt_of_pos k zero_lt_one
  have hamp : SchemeRealWeilDivisor.IsRAmple (0 : SchemeRealWeilDivisor (Spec (.of k))) := by
    have h1 : ((0 : Scheme.CartierDivisor (Spec (.of k))).toLineBundleClass).IsAmple := by
      rw [Scheme.CartierDivisor.toLineBundleClass_zero]; exact LineBundleClass.isAmple_one
    have h0 : WeilDivisor.toRealWeilDivisor
        (0 : Scheme.CartierDivisor (Spec (.of k))).toWeilDivisor = 0 := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_zero, map_zero]
    simpa [h0] using SchemeRealWeilDivisor.isRAmple_of_isAmple h1
  have hamp' : SchemeRealWeilDivisor.IsRAmple
      (WeilDivisor.toRealWeilDivisor (0 : SchemeWeilDivisor (Spec (.of k))) + 0) := by
    simpa [map_zero] using hamp
  have h0sec : divisorGlobalSections k (0 : SchemeWeilDivisor (Spec (.of k))) =
      Submodule.span k {1} := by
    ext f
    simp only [mem_divisorGlobalSections_iff, Submodule.mem_span_singleton]
    constructor
    · intro _
      have hsurj : Function.Surjective (algebraMap k (Spec (.of k)).functionField) := by
        rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField k (Spec (.of k))]
        intro z
        let x₀ := genericPoint (Spec (.of k))
        have : x₀.asIdeal.IsPrime := x₀.isPrime
        let φ := (Spec.stalkIso (.of k) x₀).commRingCatIsoToRingEquiv
        obtain ⟨a, s, hz⟩ := IsLocalization.exists_mk'_eq x₀.asIdeal.primeCompl (φ z)
        have hs0 : (s : k) ≠ 0 := fun h0 ↦ s.2 (h0 ▸ Ideal.zero_mem _)
        refine ⟨a * (s : k)⁻¹, φ.injective ?_⟩
        rw [← hz]; symm; rw [IsLocalization.mk'_eq_iff_eq_mul]
        have hφ_alg : ∀ c : k, φ (Scheme.baseRingToFunctionField k (Spec (.of k)) c) =
            algebraMap k (Localization.AtPrime x₀.asIdeal) c := fun c ↦ by
          rw [Scheme.baseRingToFunctionField_apply, Scheme.Modules.baseRingToGlobalSections_apply,
            hspec_id]
          change ((Scheme.ΓSpecIso (.of k)).inv ≫
            (Spec (.of k)).presheaf.germ ⊤ x₀ trivial ≫
            (Spec.stalkIso (.of k) x₀).hom) c = _
          have hg : (Spec (.of k)).presheaf.germ ⊤ x₀ trivial ≫
              (Spec.stalkIso (.of k) x₀).hom = (Scheme.ΓSpecIso (.of k)).hom ≫
                CommRingCat.ofHom (algebraMap k (Localization.AtPrime x₀.asIdeal)) :=
            Spec.germ_stalkMapIso_hom (R := .of k) (x := x₀)
          rw [hg, Iso.inv_hom_id_assoc]; rfl
        rw [hφ_alg, ← map_mul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
      obtain ⟨c, hc⟩ := hsurj f
      exact ⟨c, by rw [Algebra.smul_def, mul_one, hc]⟩
    · rintro ⟨c, rfl⟩
      right; intro x; exact (isEmpty_codimensionOnePoint_spec_self k).elim x
  exact ⟨hK, heps, hklt,
    SchemeWeilDivisor.isLogMinimalModel_id_of_isRNef k hK le_rfl hQ hamp'.isRNef,
    SchemeWeilDivisor.isLogCanonicalModel_id_of_isRAmple k hK le_rfl hamp',
    finiteType_divisorSectionRing_zero k h0sec⟩

end SpecSelfBaseCase

section ProjectiveLineJointWitnesses

variable (k : Type u) [Field k]

private noncomputable def bchmP1FinitePoint (c : k) :
    CodimensionOnePoint (projectiveLine k) :=
  (projectiveLineCodimOneEquivPlace k).symm
    (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C c))

private lemma bchmP1FinitePoint_ne_infinity (c : k) :
    bchmP1FinitePoint k c ≠ projectiveLineInfinityCodimOne k := by
  intro h
  have h1 := congrArg (projectiveLineCodimOneEquivPlace k) h
  rw [bchmP1FinitePoint, Equiv.apply_symm_apply, projectiveLineCodimOneEquivPlace_infinity] at h1
  exact TauCeti.Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X_sub_C c) h1

private lemma bchmP1FinitePoint_injective :
    Function.Injective (bchmP1FinitePoint k) := fun c₁ c₂ h ↦ by
  have h1 := congrArg (projectiveLineCodimOneEquivPlace k) h
  simp only [bchmP1FinitePoint, Equiv.apply_symm_apply] at h1
  exact TauCeti.Place.adicOfIrreducible_X_sub_C_injective h1

private lemma residueDegree_bchmP1FinitePoint (c : k) :
    (projectiveLine k ↘ Spec (.of k)).residueDegree
      (bchmP1FinitePoint k c : projectiveLine k) = 1 := by
  have h1 := Scheme.toPlace_degree_eq_residueDegree (k := k)
    (x := (bchmP1FinitePoint k c : projectiveLine k))
  have h2 : (projectiveLineCodimOneEquivPlace k (bchmP1FinitePoint k c)).degree = 1 := by
    rw [bchmP1FinitePoint, Equiv.apply_symm_apply]
    exact TauCeti.Place.degree_adicOfIrreducible_X_sub_C c
  have h3 := projectiveLineCodimOneEquivPlace_degree k (bchmP1FinitePoint k c)
  omega

private lemma residueDegree_bchmP1Infinity :
    (projectiveLine k ↘ Spec (.of k)).residueDegree
      (projectiveLineInfinityCodimOne k : projectiveLine k) = 1 := by
  have h1 := Scheme.toPlace_degree_eq_residueDegree (k := k)
    (x := (projectiveLineInfinityCodimOne k : projectiveLine k))
  have h2 : (projectiveLineCodimOneEquivPlace k (projectiveLineInfinityCodimOne k)).degree = 1 := by
    rw [projectiveLineCodimOneEquivPlace_infinity]; exact TauCeti.Place.degree_infty k
  have h3 := projectiveLineCodimOneEquivPlace_degree k (projectiveLineInfinityCodimOne k)
  omega

private lemma bchm_nontrivial_projectiveLine : Nontrivial (projectiveLine k) :=
  ⟨(bchmP1FinitePoint k 0 : projectiveLine k),
    (projectiveLineInfinityCodimOne k : projectiveLine k),
    fun h ↦ bchmP1FinitePoint_ne_infinity k 0 (Subtype.ext h)⟩

private lemma bchm_projectiveLineCanonicalDivisor_ne_zero :
    projectiveLineCanonicalDivisor k ≠ 0 := fun h0 ↦ by
  have hv := congrArg (fun D : SchemeWeilDivisor (projectiveLine k) ↦
    WeilDivisor.coeff D (projectiveLineInfinityCodimOne k)) h0
  rw [projectiveLineCanonicalDivisor_def, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_zero] at hv
  norm_num at hv

private lemma mem_principalSpan_of_relativeDegree_eq_zero_p1
    {W : SchemeWeilDivisor (projectiveLine k)}
    (hdeg : SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) W = 0) :
    WeilDivisor.toRealWeilDivisor W ∈
      SchemeRealWeilDivisor.principalSpan (X := projectiveLine k) := by
  have (x : projectiveLine k) :
      UniqueFactorizationMonoid ((projectiveLine k).presheaf.stalk x) := by
    have hx : x ∈ Set.range (projectiveLine.polynomialChartι k 0) ∪
        Set.range (projectiveLine.polynomialChartι k 1) := by
      rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι]; trivial
    have hpir : ∀ (i : Fin 2) (y : Spec (.of k[X])),
        projectiveLine.polynomialChartι k i y = x →
        IsPrincipalIdealRing ((projectiveLine k).presheaf.stalk x) := fun i y hy ↦ by
      subst hy
      let e₁ := (Spec.stalkIso (.of k[X]) y).commRingCatIsoToRingEquiv
      have hpir₀ : IsPrincipalIdealRing ((Spec (.of k[X])).presheaf.stalk y) :=
        IsPrincipalIdealRing.of_surjective e₁.symm.toRingHom e₁.symm.surjective
      let e₂ :=
        (asIso ((projectiveLine.polynomialChartι k i).stalkMap y)).commRingCatIsoToRingEquiv
      exact IsPrincipalIdealRing.of_surjective e₂.symm.toRingHom e₂.symm.surjective
    have : IsPrincipalIdealRing ((projectiveLine k).presheaf.stalk x) := by
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact hpir 0 y hy
      · exact hpir 1 y hy
    infer_instance
  have hP := SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial W
  let C := hP.cartierDivisorOfIsNormalScheme
  have hC : C.toWeilDivisor = W := SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP
  obtain ⟨g, hg⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_one_iff.mp <| by
    apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
    have _ := isDiscreteValuationRing_stalk_of_smooth (X := projectiveLine k) k
    have _ : Fact (∀ y : projectiveLine k, Order.coheight y ≤ 1) :=
      ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
    simp only [Function.comp_apply, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul]
    rw [Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := k)
        (Scheme.IsCurveOver.coheight_le_one (k := k)) C,
      Scheme.CartierDivisor.relativeDegree_apply, hC, hdeg, LineBundleClass.eulerDegree_one]
  rw [show W = (WeilDivisor.OrderSystem.ofScheme (projectiveLine k)).principalDivisor
      (Additive.ofMul g) by
    rw [← Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (Additive.ofMul g),
      toMul_ofMul, hg, hC]]
  exact Submodule.subset_span ⟨Additive.ofMul g, rfl⟩

-- Non-degenerate universe-polymorphic joint-hypothesis witness (under standard Lean axioms)
-- for `bchm_finiteType_canonicalRing`: `(ℙ¹_k, (1/2)[∞])` is klt with `Nontrivial ℙ¹_k`,
-- `K ≠ 0`, `Δ ≠ 0`, and finitely generated log canonical ring.
example [CharZero k] :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of k))) (_ : IsIntegral X)
      (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k)
      (K_X : SchemeWeilDivisor X) (Δ : SchemeRatWeilDivisor X),
      Nontrivial X ∧ K_X ≠ 0 ∧ Δ ≠ 0 ∧
      SchemeWeilDivisor.IsKlt k K_X (RatWeilDivisor.toRealWeilDivisor Δ) ∧
      Algebra.FiniteType k
        (divisorSectionRing k
          (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ)) := by
  let Δ : SchemeRatWeilDivisor (projectiveLine k) :=
    Finsupp.single (projectiveLineInfinityCodimOne k) (1 / 2 : ℚ)
  have hklt : SchemeWeilDivisor.IsKlt k (projectiveLineCanonicalDivisor k)
      (RatWeilDivisor.toRealWeilDivisor Δ) := by
    refine isKlt_projectiveLine_of_forall_lt k ?_ ?_
    · intro x; rw [RatWeilDivisor.toRealWeilDivisor_single]
      exact Finsupp.single_nonneg.mpr (by norm_num) x
    · intro x; rw [RatWeilDivisor.toRealWeilDivisor_single]
      by_cases hx : x = projectiveLineInfinityCodimOne k
      · subst hx; simp; norm_num
      · simp [Finsupp.single_eq_of_ne hx]
  have hft : Algebra.FiniteType k
      (divisorSectionRing k
        (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) +
          RatWeilDivisor.toRealWeilDivisor Δ)) := by
    have hΔ : RatWeilDivisor.toRealWeilDivisor Δ =
        Finsupp.single (projectiveLineInfinityCodimOne k) ((1 : ℕ) / (2 : ℕ) : ℝ) := by
      rw [RatWeilDivisor.toRealWeilDivisor_single]; norm_num
    rw [hΔ]; exact bchm_baseCase_projectiveLine_rat_canonicalRing k 1 2 zero_lt_two
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun D : SchemeRatWeilDivisor (projectiveLine k) ↦
      D (projectiveLineInfinityCodimOne k)) h0
    simp [Δ] at hv
  exact ⟨projectiveLine k, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, projectiveLineCanonicalDivisor k, Δ,
    bchm_nontrivial_projectiveLine k, bchm_projectiveLineCanonicalDivisor_ne_zero k, hΔ_ne,
    hklt, hft⟩

-- Non-degenerate universe-polymorphic joint-hypothesis witness (under standard Lean axioms)
-- for `bchm_exists_logMinimalModel` and `bchm_exists_logCanonicalModel`:
-- `(ℙ¹_k, (3/4)[0] + (3/4)[1] + (3/4)[∞])` is klt of log general type (`Nontrivial ℙ¹_k`,
-- `K ≠ 0`, `Δ ≠ 0`) with `id_{ℙ¹_k}` both its log minimal and log canonical model.
example [CharZero k] :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of k))) (_ : IsIntegral X)
      (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k)
      (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X),
      Nontrivial X ∧ K_X ≠ 0 ∧ Δ ≠ 0 ∧
      SchemeWeilDivisor.IsKlt k K_X Δ ∧
      SchemeRealWeilDivisor.IsRPseudoEffective (WeilDivisor.toRealWeilDivisor K_X + Δ) ∧
      SchemeRealWeilDivisor.IsRBig (WeilDivisor.toRealWeilDivisor K_X + Δ) ∧
      ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
        (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
        (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
        (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
        SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y ∧
        SchemeWeilDivisor.IsLogCanonicalModel k K_X Δ φ K_Y ∧
        SchemeWeilDivisor.IsKlt k K_Y (SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) ∧
        SchemeRealWeilDivisor.IsRSemiample
          (WeilDivisor.toRealWeilDivisor K_Y +
            SchemeRealWeilDivisor.birationalPushforward φ hφ Δ) := by
  let p₀ := bchmP1FinitePoint k 0; let p₁ := bchmP1FinitePoint k 1
  let pinf := projectiveLineInfinityCodimOne k
  have h01 : p₀ ≠ p₁ := fun h ↦ zero_ne_one (bchmP1FinitePoint_injective k h)
  have h0inf : p₀ ≠ pinf := bchmP1FinitePoint_ne_infinity k 0
  have h1inf : p₁ ≠ pinf := bchmP1FinitePoint_ne_infinity k 1
  let Δ : SchemeRealWeilDivisor (projectiveLine k) :=
    Finsupp.single p₀ (3 / 4 : ℝ) + Finsupp.single p₁ (3 / 4 : ℝ) +
      Finsupp.single pinf (3 / 4 : ℝ)
  have hΔ_nonneg : 0 ≤ Δ := fun x ↦ by
    simp only [Δ, Finsupp.coe_add, Pi.add_apply]
    exact add_nonneg (add_nonneg (Finsupp.single_nonneg.mpr (by norm_num) x)
      (Finsupp.single_nonneg.mpr (by norm_num) x)) (Finsupp.single_nonneg.mpr (by norm_num) x)
  have hΔ_lt : ∀ x, Δ x < 1 := fun x ↦ by
    classical
    simp only [Δ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    by_cases hx0 : x = p₀
    · subst hx0; simp only [ite_true, ite_eq_right h01.symm, ite_eq_right h0inf.symm]; norm_num
    · by_cases hx1 : x = p₁
      · subst hx1; simp only [ite_eq_right h01, ite_true, ite_eq_right h1inf.symm]; norm_num
      · by_cases hxinf : x = pinf
        · subst hxinf; simp only [ite_eq_right h0inf, ite_eq_right h1inf, ite_true]; norm_num
        · simp only [ite_eq_right (Ne.symm hx0), ite_eq_right (Ne.symm hx1),
            ite_eq_right (Ne.symm hxinf)]; norm_num
  have hklt : SchemeWeilDivisor.IsKlt k (projectiveLineCanonicalDivisor k) Δ :=
    isKlt_projectiveLine_of_forall_lt k hΔ_nonneg hΔ_lt
  let H := (Scheme.CartierDivisor.toLineBundleClass_surjective (LineBundleClass.mk
    (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) 1,
      inferInstance⟩ : InvertibleSheaf (projectiveLine k)))).choose
  have hH_cls : H.toLineBundleClass = LineBundleClass.mk
      (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) 1,
        inferInstance⟩ : InvertibleSheaf (projectiveLine k)) :=
    (Scheme.CartierDivisor.toLineBundleClass_surjective _).choose_spec
  have hH_amp : H.toLineBundleClass.IsAmple := by
    rw [hH_cls]; exact projectiveLine.isAmple_twistingSheaf_one k
  have hdegH :
      SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) H.toWeilDivisor = 1 := by
    rw [← Scheme.CartierDivisor.relativeDegree_apply,
      ← Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := k)
        (Scheme.IsCurveOver.coheight_le_one (k := k)) H,
      hH_cls, LineBundleClass.eulerDegree_mk, projectiveLine.eulerDegree_twistingSheaf]
  let W : SchemeWeilDivisor (projectiveLine k) :=
    (3 : ℤ) • WeilDivisor.ofPoint p₀ + (3 : ℤ) • WeilDivisor.ofPoint p₁ -
      (5 : ℤ) • WeilDivisor.ofPoint pinf - H.toWeilDivisor
  have hdegW : SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) W = 0 := by
    simp only [W, map_sub, map_add, map_zsmul, SchemeWeilDivisor.relativeDegree_ofPoint, hdegH]
    rw [residueDegree_bchmP1FinitePoint k 0, residueDegree_bchmP1FinitePoint k 1,
      residueDegree_bchmP1Infinity k]; norm_num
  have hlin : SchemeRealWeilDivisor.IsRLinearEquiv
      (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) + Δ)
      ((1 / 4 : ℝ) • WeilDivisor.toRealWeilDivisor H.toWeilDivisor) := by
    rw [SchemeRealWeilDivisor.isRLinearEquiv_iff]
    have h1p (p : CodimensionOnePoint (projectiveLine k)) :
        WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint p) = Finsupp.single p (1 : ℝ) := by
      rw [WeilDivisor.toRealWeilDivisor_def, AddMonoidHom.comp_apply,
        WeilDivisor.toRatWeilDivisor_ofPoint]
      exact (RatWeilDivisor.toRealWeilDivisor_single _ 1).trans (by simp)
    have hK_single : WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) =
        Finsupp.single pinf (-2 : ℝ) := by
      rw [projectiveLineCanonicalDivisor_def, map_zsmul, h1p, Finsupp.smul_single, zsmul_eq_mul]
      norm_num; rfl
    have hW : WeilDivisor.toRealWeilDivisor W =
        Finsupp.single p₀ (3 : ℝ) + Finsupp.single p₁ (3 : ℝ) -
          Finsupp.single pinf (5 : ℝ) - WeilDivisor.toRealWeilDivisor H.toWeilDivisor := by
      simp only [W, map_sub, map_add, map_zsmul, h1p, Finsupp.smul_single, zsmul_eq_mul]; norm_num
    have hdiff : WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) + Δ -
        (1 / 4 : ℝ) • WeilDivisor.toRealWeilDivisor H.toWeilDivisor =
        (1 / 4 : ℝ) • WeilDivisor.toRealWeilDivisor W := by
      rw [hW]; ext x; classical
      simp only [Δ, hK_single, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
      split_ifs <;> ring
    rw [hdiff]
    exact Submodule.smul_mem _ _ (mem_principalSpan_of_relativeDegree_eq_zero_p1 k hdegW)
  have hamp : SchemeRealWeilDivisor.IsRAmple
      (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) + Δ) :=
    hlin.isRAmple_iff.mpr ((SchemeRealWeilDivisor.isRAmple_of_isAmple hH_amp).smul (by norm_num))
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun D : SchemeRealWeilDivisor (projectiveLine k) ↦ D pinf) h0
    classical
    simp only [Δ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      ite_eq_right (fun h ↦ absurd h h0inf), ite_eq_right (fun h ↦ absurd h h1inf),
      ite_true, Finsupp.coe_zero, Pi.zero_apply] at hv
    norm_num at hv
  exact ⟨projectiveLine k, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, projectiveLineCanonicalDivisor k, Δ,
    bchm_nontrivial_projectiveLine k, bchm_projectiveLineCanonicalDivisor_ne_zero k, hΔ_ne, hklt,
    hamp.isRNef.isRPseudoEffective, hamp.isRBig,
    projectiveLine k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Scheme.RationalMap.id (projectiveLine k), inferInstance,
    ⟨⟨_, Scheme.Hom.isOver_toPartialMap (Category.id_comp _), rfl⟩⟩,
    Scheme.RationalMap.IsBirationalContraction.id (projectiveLine k),
    projectiveLineCanonicalDivisor k,
    SchemeWeilDivisor.isLogMinimalModel_id_of_isRNef k hklt.1 hΔ_nonneg
      (isQFactorial_projectiveLine k) hamp.isRNef,
    SchemeWeilDivisor.isLogCanonicalModel_id_of_isRAmple k hklt.1 hΔ_nonneg hamp,
    by simpa using hklt,
    by simpa using hamp.isRSemiample⟩

end ProjectiveLineJointWitnesses

section RelativeBaseCaseAndSharpness

/-- **Relative Base Case (under standard Lean axioms) on $\mathrm{Spec}\,k$**: over any field $k$,
the pair $(\mathrm{Spec}\,k, 0)$ satisfies all relative BCHM hypotheses over
$\mathrm{id}_{\mathrm{Spec}\,k}$ and its identity rational map realizes a $\mathbb{Q}$-factorial
klt relative log minimal model with relatively $\mathbb{R}$-semiample adjoint divisor. -/
theorem bchm_relBaseCase_spec_self (k : Type u) [Field k] :
    let X : Scheme.{u} := Spec (.of k)
    let π : X ⟶ X := X ↘ Spec (.of k)
    SchemeWeilDivisor.IsKlt k (0 : SchemeWeilDivisor X) 0 ∧
    SchemeRealWeilDivisor.IsRelRPseudoEffective π
      (WeilDivisor.toRealWeilDivisor (0 : SchemeWeilDivisor X) + 0) ∧
    SchemeRealWeilDivisor.IsRelRBig π
      (WeilDivisor.toRealWeilDivisor (0 : SchemeWeilDivisor X) + 0) ∧
    IsRelLogMinimalModel k π π (0 : SchemeWeilDivisor X) 0
      (AlgebraicGeometry.Scheme.RationalMap.id X) 0 ∧
    SchemeRealWeilDivisor.IsRelRSemiample π
      (WeilDivisor.toRealWeilDivisor (0 : SchemeWeilDivisor X) +
        SchemeRealWeilDivisor.birationalPushforward
          (AlgebraicGeometry.Scheme.RationalMap.id X)
          (Scheme.RationalMap.IsBirationalContraction.id X) 0) := by
  have hbase := bchm_baseCase_spec_self k
  have hamp : SchemeRealWeilDivisor.IsRAmple
      (WeilDivisor.toRealWeilDivisor (0 : SchemeWeilDivisor (Spec (.of k))) + 0) := by
    have h1 : ((0 : Scheme.CartierDivisor (Spec (.of k))).toLineBundleClass).IsAmple := by
      rw [Scheme.CartierDivisor.toLineBundleClass_zero]; exact LineBundleClass.isAmple_one
    have h0 : WeilDivisor.toRealWeilDivisor
        (0 : Scheme.CartierDivisor (Spec (.of k))).toWeilDivisor = 0 := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_zero, map_zero]
    simpa [h0, map_zero] using SchemeRealWeilDivisor.isRAmple_of_isAmple h1
  refine ⟨hbase.2.2.1,
    (SchemeRealWeilDivisor.isRelRPseudoEffective_over_spec_iff k _).mpr
      hamp.isRBig.isRPseudoEffective,
    (SchemeRealWeilDivisor.isRelRBig_over_spec_iff k _).mpr hamp.isRBig,
    (isRelLogMinimalModel_over_spec_iff k _ _ _ _).mpr hbase.2.2.2.1, ?_⟩
  rw [SchemeRealWeilDivisor.birationalPushforward_id,
    SchemeRealWeilDivisor.isRelRSemiample_over_spec_iff k]
  exact hamp.isRSemiample

private lemma pullbackRCartier_mem_principalSpan {W Y : Scheme.{u}}
    [IsIntegral W] [IsNoetherian W] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    (q : W ⟶ Y) [IsDominant q] {D : SchemeRealWeilDivisor Y}
    (hD : D ∈ SchemeRealWeilDivisor.principalSpan (X := Y)) :
    SchemeRealWeilDivisor.pullbackRCartier q D
      (SchemeRealWeilDivisor.isRCartier_of_mem_principalSpan hD) ∈
      SchemeRealWeilDivisor.principalSpan (X := W) := by
  refine Submodule.span_induction (p := fun z hz ↦ SchemeRealWeilDivisor.pullbackRCartier q z
      (SchemeRealWeilDivisor.isRCartier_of_mem_principalSpan hz) ∈
        SchemeRealWeilDivisor.principalSpan (X := W))
    ?_ (by rw [SchemeRealWeilDivisor.pullbackRCartier_zero]; exact Submodule.zero_mem _)
    (fun _ _ ha hb hpa hpb ↦ by
      rw [SchemeRealWeilDivisor.pullbackRCartier_add q
        (SchemeRealWeilDivisor.isRCartier_of_mem_principalSpan ha)
        (SchemeRealWeilDivisor.isRCartier_of_mem_principalSpan hb)]
      exact Submodule.add_mem _ hpa hpb)
    (fun r _ ha hpa ↦ by
      rw [SchemeRealWeilDivisor.pullbackRCartier_smul q r
        (SchemeRealWeilDivisor.isRCartier_of_mem_principalSpan ha)]
      exact Submodule.smul_mem _ r hpa) hD
  rintro _ ⟨g, rfl⟩
  let u : Y.functionFieldˣ := Additive.toMul g
  let u' := Units.map q.functionFieldMap.hom.toMonoidHom u
  have hC : Scheme.RealCartierDivisor.toSchemeRealWeilDivisor
      ((1 : ℝ) ⊗ₜ[ℤ] Scheme.principalCartierDivisor Y u) =
      WeilDivisor.toRealWeilDivisor ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor g) := by
    rw [Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
    exact congrArg WeilDivisor.toRealWeilDivisor
      (Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor g)
  have hW : WeilDivisor.toRealWeilDivisor (Scheme.principalCartierDivisor W u').toWeilDivisor =
      WeilDivisor.toRealWeilDivisor
        ((WeilDivisor.OrderSystem.ofScheme W).principalDivisor (Additive.ofMul u')) :=
    congrArg WeilDivisor.toRealWeilDivisor
      (Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (Additive.ofMul u'))
  rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq q _ hC,
    Scheme.RealCartierDivisor.pullback_tmul, Scheme.CartierDivisor.pullback_principalCartierDivisor,
    Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul, hW]
  exact Submodule.subset_span ⟨_, rfl⟩

private lemma pullbackRCartier_isRSemiample {W Y : Scheme.{u}} [IsIntegral W] [IsNoetherian W]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] (q : W ⟶ Y) [IsDominant q]
    {D : SchemeRealWeilDivisor Y} (hsa : D.IsRSemiample) :
    (SchemeRealWeilDivisor.pullbackRCartier q D hsa.isRCartier).IsRSemiample := by
  have hRC_D := hsa.isRCartier; obtain ⟨n, c, S, hc, hS, hlin⟩ := hsa
  have hsum_eq : ∀ s : Finset (Fin n), ∃ hrc : SchemeRealWeilDivisor.IsRCartier
      (∑ i ∈ s, c i • WeilDivisor.toRealWeilDivisor (S i).toWeilDivisor),
      SchemeRealWeilDivisor.pullbackRCartier q _ hrc = ∑ i ∈ s, c i •
        WeilDivisor.toRealWeilDivisor (Scheme.CartierDivisor.pullback q (S i)).toWeilDivisor :=
    fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨SchemeRealWeilDivisor.isRCartier_zero,
          by simp [SchemeRealWeilDivisor.pullbackRCartier_zero]⟩
      | insert a s ha ih =>
        obtain ⟨hrc_s, heq_s⟩ := ih
        have hCa := Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul (c a) (S a)
        have hrc_a : SchemeRealWeilDivisor.IsRCartier
            (c a • WeilDivisor.toRealWeilDivisor (S a).toWeilDivisor) := ⟨_, hCa⟩
        refine ⟨by rw [Finset.sum_insert ha]; exact hrc_a.add hrc_s, ?_⟩
        simp only [Finset.sum_insert ha]
        rw [SchemeRealWeilDivisor.pullbackRCartier_add q hrc_a hrc_s, heq_s,
          SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq q hrc_a hCa,
          Scheme.RealCartierDivisor.pullback_tmul,
          Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul]
  obtain ⟨hsum_rc, hpb_sum⟩ := hsum_eq Finset.univ
  refine ⟨n, c, fun i ↦ Scheme.CartierDivisor.pullback q (S i), hc, fun i ↦ by
    dsimp only; rw [← Scheme.CartierDivisor.toLineBundleClass_pullback]; exact (hS i).pullback q,
    ?_⟩
  rw [SchemeRealWeilDivisor.isRLinearEquiv_iff] at hlin ⊢
  have hsub : SchemeRealWeilDivisor.pullbackRCartier q D hRC_D - ∑ i : Fin n, c i •
      WeilDivisor.toRealWeilDivisor (Scheme.CartierDivisor.pullback q (S i)).toWeilDivisor =
      SchemeRealWeilDivisor.pullbackRCartier q
        (D - ∑ i : Fin n, c i • WeilDivisor.toRealWeilDivisor (S i).toWeilDivisor)
        (SchemeRealWeilDivisor.isRCartier_of_mem_principalSpan hlin) := by
    rw [← hpb_sum, sub_eq_iff_eq_add, ← SchemeRealWeilDivisor.pullbackRCartier_add q _ hsum_rc]
    congr 1; exact (sub_add_cancel _ _).symm
  rw [hsub]; exact pullbackRCartier_mem_principalSpan q hlin

private lemma isRNef_of_isSemiample {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W]
    {S : Scheme.CartierDivisor W} (hS : S.toLineBundleClass.IsSemiample) :
    SchemeRealWeilDivisor.IsRNef (WeilDivisor.toRealWeilDivisor S.toWeilDivisor) := by
  let DS : SchemeRealWeilDivisor W := WeilDivisor.toRealWeilDivisor S.toWeilDivisor
  refine ⟨⟨1 ⊗ₜ[ℤ] S, by
    rw [Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]⟩, fun A hA ↦ ?_⟩
  obtain ⟨m, hm, hbase⟩ := LineBundleClass.isSemiample_iff.mp hS
  obtain ⟨n, hn, c, B, hc, hB, hlin⟩ := hA
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let N0 : ℝ := ((n' + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N0 := Nat.cast_pos.mpr (Nat.succ_pos n')
  have h1 : ∀ i : Fin (n' + 1), SchemeRealWeilDivisor.IsRAmple
      (DS + (N0 * c i) • WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor) := fun i ↦ by
    have hd : 0 < N0 * c i := mul_pos hN_pos (hc i)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (N0 * c i * (m : ℝ)))
    let k : ℕ := (N + 1) * m
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos N) hm)
    have hlt : 1 / (k : ℝ) < N0 * c i := by
      rw [div_lt_iff₀ hk_pos]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hN' : 1 < (N : ℝ) * (N0 * c i * (m : ℝ)) := (div_lt_iff₀ (mul_pos hd hm_pos)).mp hN
      rw [show (k : ℝ) = ((N : ℝ) + 1) * (m : ℝ) by simp [k]]; nlinarith [mul_pos hd hm_pos]
    have hbase_k : (S.toLineBundleClass ^ k).baseLocus = ∅ := by
      rw [show k = m * (N + 1) from Nat.mul_comm _ _, pow_mul]
      exact Set.subset_empty_iff.mp
        ((LineBundleClass.baseLocus_pow_subset _ (Nat.succ_pos N)).trans hbase.subset)
    have hcls : (k • S).toLineBundleClass = S.toLineBundleClass ^ k := by
      simpa [Scheme.CartierDivisor.toLineBundleClassHom_apply] using congrArg Additive.toMul
        (map_nsmul (Scheme.CartierDivisor.toLineBundleClassHom (X := W)) k S)
    have hmk : (k • S).toLineBundleClass = LineBundleClass.mk (k • S).toInvertibleSheaf :=
      Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr
        ⟨(eqToIso (Scheme.CartierDivisor.toInvertibleSheaf_obj (k • S))).symm⟩
    have hgg : (k • S).toInvertibleSheaf.IsGloballyGenerated :=
      (LineBundleClass.baseLocus_eq_empty_iff_forall_isGloballyGenerated.mp hbase_k) _
        (hmk.symm.trans hcls)
    have hamp_k : (k • S + B i).toLineBundleClass.IsAmple := by
      rw [Scheme.CartierDivisor.toLineBundleClass_add, mul_comm, hmk]
      exact (hB i).mul_of_isGloballyGenerated hgg
    have hadd : WeilDivisor.toRealWeilDivisor (k • S + B i).toWeilDivisor =
        (k : ℝ) • DS + WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_add, map_nsmul, map_add,
        map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Scheme.CartierDivisor.toWeilDivisorHom_apply,
        Scheme.CartierDivisor.toWeilDivisorHom_apply]
    have heq : DS + (N0 * c i) • WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor =
        (1 / (k : ℝ)) • WeilDivisor.toRealWeilDivisor (k • S + B i).toWeilDivisor +
        (N0 * c i - 1 / (k : ℝ)) • WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor := by
      rw [hadd, smul_add, smul_smul, one_div_mul_cancel hk_pos.ne', one_smul, sub_smul]; abel
    rw [heq]
    exact ((SchemeRealWeilDivisor.isRAmple_of_isAmple hamp_k).smul (div_pos one_pos hk_pos)).add
      ((SchemeRealWeilDivisor.isRAmple_of_isAmple (hB i)).smul (sub_pos.mpr hlt))
  have hsum_amp : ∀ (r : ℕ) (f : Fin (r + 1) → SchemeRealWeilDivisor W),
      (∀ j, (f j).IsRAmple) → (∑ j : Fin (r + 1), f j).IsRAmple := fun r ↦ by
    induction r with
    | zero => intro f hf; rw [Fin.sum_univ_one]; exact hf 0
    | succ r ih => intro f hf; rw [Fin.sum_univ_castSucc]
                   exact (ih (fun j ↦ f j.castSucc) (fun j ↦ hf _)).add (hf _)
  have hsum_eq : DS + ∑ i : Fin (n' + 1), c i •
      WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor = ∑ i : Fin (n' + 1), (1 / N0) •
        (DS + (N0 * c i) • WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor) := by
    simp_rw [smul_add, smul_smul, ← mul_assoc, one_div_mul_cancel hN_pos.ne', one_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, show ((n' + 1 : ℕ) : ℝ) = N0 from rfl,
      mul_one_div_cancel hN_pos.ne', one_smul]
  exact ((SchemeRealWeilDivisor.IsRLinearEquiv.refl DS).add hlin).isRAmple_iff.mpr (hsum_eq ▸
    hsum_amp n' _ fun i ↦ (h1 i).smul (div_pos one_pos hN_pos))

private lemma isRNef_of_isRSemiample {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W]
    {D : SchemeRealWeilDivisor W} (hD : D.IsRSemiample) : D.IsRNef := by
  classical
  obtain ⟨n, c, S, hc, hS, hlin⟩ := hD; refine hlin.isRNef_iff.mpr ?_
  have hfin : ∀ s : Finset (Fin n), SchemeRealWeilDivisor.IsRNef
      (∑ i ∈ s, c i • WeilDivisor.toRealWeilDivisor (S i).toWeilDivisor) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using SchemeRealWeilDivisor.isRNef_zero (X := W)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact ((isRNef_of_isSemiample (hS a)).smul (hc a)).add ih
  exact hfin Finset.univ

private lemma pullbackRCartier_eq_comapOpenImmersionBCHM {W X : Scheme.{u}}
    [IsIntegral W] [IsNoetherian W] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    (j : W ⟶ X) [IsOpenImmersion j] [IsDominant j] {D : SchemeRealWeilDivisor X}
    (hD : D.IsRCartier) :
    SchemeRealWeilDivisor.pullbackRCartier j D hD = comapOpenImmersionBCHM j D := by
  obtain ⟨C, hC⟩ := hD
  rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq j ⟨C, hC⟩ hC, ← hC]; clear hC
  induction C using TensorProduct.inductionOn with
  | tmul r A =>
    rw [Scheme.RealCartierDivisor.pullback_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul,
      show comapOpenImmersionBCHM j (r • WeilDivisor.toRealWeilDivisor A.toWeilDivisor) =
        r • comapOpenImmersionBCHM j (WeilDivisor.toRealWeilDivisor A.toWeilDivisor) by
          ext y; rfl,
      comapOpenImmersionBCHM_toRealWeilDivisor_cartier j A]
  | add C₁ C₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; ext y; rfl

/-- **Relative Hypothesis-Sharpness Counterexample (under standard Lean axioms)**: dropping
$\pi$-pseudo-effectivity in `bchm_exists_relLogMinimalModel` fails for
$\pi : \mathbb{P}^1_{\mathbb{Q}} \to \mathrm{Spec}\,\mathbb{Q}$ with boundary $\Delta = 0$:
$(\mathbb{P}^1_{\mathbb{Q}}, 0)$ is klt, $K_{\mathbb{P}^1_{\mathbb{Q}}} + 0$ is not
$\pi$-pseudo-effective, and no relative log minimal model with relatively $\mathbb{R}$-semiample
adjoint divisor exists over $\mathrm{Spec}\,\mathbb{Q}$. -/
theorem bchm_relSharpness_not_isRelRPseudoEffective_projectiveLine_rat :
    let π := projectiveLine ℚ ↘ Spec (.of ℚ)
    SchemeWeilDivisor.IsKlt ℚ (projectiveLineCanonicalDivisor ℚ) 0 ∧
    ¬ SchemeRealWeilDivisor.IsRelRPseudoEffective π
        (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + 0) ∧
    ¬ ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℚ))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
        (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver ℚ)
        (π_Y : Y ⟶ Spec (.of ℚ)) (_ : π_Y.IsOver (Spec (.of ℚ)))
        (_ : AlgebraicGeometry.IsProjective π_Y)
        (φ : projectiveLine ℚ ⤏ Y) (_ : φ.IsBirational) (_ : φ.IsOver π π_Y)
        (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
        IsRelLogMinimalModel ℚ π π_Y (projectiveLineCanonicalDivisor ℚ) 0 φ K_Y ∧
        SchemeRealWeilDivisor.IsRelRSemiample π_Y
          (WeilDivisor.toRealWeilDivisor K_Y +
            SchemeRealWeilDivisor.birationalPushforward φ hφ 0) := by
  have hsh := bchm_sharpness_not_isRPseudoEffective_projectiveLine_rat
  refine ⟨hsh.1, fun hpseff ↦ hsh.2.1
    ((SchemeRealWeilDivisor.isRelRPseudoEffective_over_spec_iff ℚ _).mp hpseff), ?_⟩
  rintro ⟨Y, _, _, _, _, _, _, π_Y, hπ_Y_over, _, φ, _, _, hφ, K_Y, hrelMM, hsa⟩
  have hπ_Y_eq : π_Y = Y ↘ Spec (.of ℚ) := by
    have hcomp := hπ_Y_over.comp_over
    have hid : (Spec (.of ℚ) ↘ Spec (.of ℚ)) = 𝟙 (Spec (.of ℚ)) := by
      change Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)) = 𝟙 _
      simp [Algebra.algebraMap_self]
    rwa [hid, Category.comp_id] at hcomp
  subst hπ_Y_eq
  have hsa_abs := (SchemeRealWeilDivisor.isRelRSemiample_over_spec_iff ℚ _).mp hsa
  obtain ⟨_, _, _, _, _, hφ', _, _, hRC_X, hRC_Y,
    ⟨W, _, _, _, _, _, p, _, _, q, _, _, hcomp⟩, hall⟩ := hrelMM
  have hle := (hall W p q hcomp).1
  have : IsIso p := isIso_of_isModification_projectiveLine ℚ p
  let K : SchemeRealWeilDivisor (projectiveLine ℚ) :=
    WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + 0
  let D₁ := SchemeRealWeilDivisor.pullbackRCartier q (WeilDivisor.toRealWeilDivisor K_Y +
    SchemeRealWeilDivisor.birationalPushforward φ hφ' 0) hRC_Y
  let D₂ := SchemeRealWeilDivisor.pullbackRCartier p K hRC_X
  obtain ⟨C₁, hC₁⟩ := SchemeRealWeilDivisor.isRCartier_pullbackRCartier q _ hRC_Y
  obtain ⟨C₂, hC₂⟩ := SchemeRealWeilDivisor.isRCartier_pullbackRCartier p _ hRC_X
  have hpseff_W : D₂.IsRPseudoEffective := by
    rw [show D₂ = D₁ + (D₂ - D₁) from (add_sub_cancel D₁ D₂).symm]
    exact (isRNef_of_isRSemiample (pullbackRCartier_isRSemiample q hsa_abs)).isRPseudoEffective.add
      (SchemeRealWeilDivisor.IsRCartier.isRPseudoEffective_of_nonneg
        ⟨C₂ - C₁, by rw [map_sub, hC₂, hC₁]⟩ (sub_nonneg.mpr hle))
  refine hsh.2.1 ⟨hRC_X, fun A hA ↦ ⟨hRC_X.add hA.isRCartier, ?_⟩⟩
  have hbig_W := (hpseff_W.2 _ (comapOpenImmersionBCHM_isRAmple p hA)).2
  rw [show D₂ = comapOpenImmersionBCHM p K from
      pullbackRCartier_eq_comapOpenImmersionBCHM p hRC_X,
    ← show comapOpenImmersionBCHM p (K + A) =
      comapOpenImmersionBCHM p K + comapOpenImmersionBCHM p A by ext y; rfl] at hbig_W
  have hback : comapOpenImmersionBCHM (inv p) (comapOpenImmersionBCHM p (K + A)) = K + A := by
    ext x; change (K + A) ⟨p (inv p x.1), _⟩ = _
    exact congrArg (K + A) (Subtype.ext
      (congrArg (fun f : projectiveLine ℚ ⟶ projectiveLine ℚ ↦ f x.1) (IsIso.inv_hom_id p)))
  exact hback ▸ comapOpenImmersionBCHM_isBigWeilDivisor (inv p) hbig_W

end RelativeBaseCaseAndSharpness
end StandardAxiomsBaseCasesAndSharpness
end
end PaperLib.AlgebraicGeometry.Birational
