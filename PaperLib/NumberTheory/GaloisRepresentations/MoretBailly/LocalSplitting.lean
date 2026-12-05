module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Smooth.Hypersurface

import Mathlib.Algebra.Polynomial.Identities
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.NormNum.Prime

/-!
# Local Splitting of Extensions and Hensel Jacobian Lifting on Smooth Affine Hypersurfaces

This module develops the local algebraic and $p$-adic analytic foundations of Moret-Bailly's
theorem on algebraic points with prescribed local conditions (Moret-Bailly 1989, Section 1) and
the Harris--Shepherd-Barron--Taylor smooth hypersurface specialization argument
(Harris--Shepherd-Barron--Taylor 2010, Lemma 1.3):

1. **Totally split polynomials and local embedding factorization**: `IsLocallyTotallySplitIn`
   characterizes monic separable polynomials $f \in F[X]$ splitting over $F_v / F$ with local roots
   in $\Omega_v \subseteq F_v$, proving distinct linear factorization over $F_v$ and showing every
   $F$-algebra map $\iota \colon E \to L$ from $F(\theta)$ or any splitting field of $f$ into
   $L / F_v$ sends roots into $\mathrm{algebraMap}(F_v, L)(\Omega_v)$ and factors through $F_v$.
2. **Smooth affine hypersurface Jacobian criterion and $p$-adic implicit Hensel lifting**:
   `coordSlice` and `IsSmoothHypersurfacePoint` connect smooth points to standard-smooth Jacobian
   localizations (`MvPolynomial.isStandardSmoothOfRelativeDimension_localizationAway_pderiv`) and
   establish the quantitative $p$-adic implicit Hensel neighborhood theorem over $\mathbb{Z}_p$ and
   $\mathbb{Q}_p$, lifting global rational and locally totally split approximations.
3. **Concrete $5$-adic smooth witnesses and $3$-adic singular sharpness counterexample**:
   explicit witnesses over $\mathbb{Q}_5$ and $\mathbb{Z}_5$ ($X^2 + 1$, $X^2 - 6$, the unit
   circle $x_0^2 + x_1^2 - 1 = 0$, the isotropic conic $x_0^2 + x_1^2 = 0$, and the elliptic curve
   $x_1^2 - (x_0^3 - x_0 + 1) = 0$) and sharpness on the singular $3$-adic cone $x_0^2 - 3 x_1^2$
   at $(0, 0)$ for all perturbations $x_1 = 3^k$.

## Main declarations

- `IsLocallyTotallySplitIn`, `IsLocallyTotallySplitIn.exists_linear_factorization`,
  `IsLocallyTotallySplitIn.isSplittingField_embedding_subset`.
- `coordSlice`, `IsSmoothHypersurfacePoint`,
  `IsSmoothHypersurfacePoint.standardSmooth_chart_and_section`.
- `implicit_hensel_hypersurface_neighborhood`, `rational_approx_lifts_to_smooth_padic_point`,
  `totallySplit_extension_approx_lifts_to_smooth_padic_point`,
  `singularCone_padic3_no_lift_pow_three`.
-/

public section

namespace NumberTheory.GaloisRepresentations.LocalSplitting

/-! ### 1. Totally Split Polynomials and Local Embedding Factorization -/

section TotallySplitDefs

variable {F : Type*} [Field F]

/-- A polynomial $f \in F[X]$ is *locally totally split in* $\Omega_v \subseteq F_v$ if $f$ is
monic and separable, $f_{F_v}$ splits over $F_v$, and all local roots lie in $\Omega_v$. -/
@[expose]
def IsLocallyTotallySplitIn (f : Polynomial F) (Fv : Type*) [Field Fv] [Algebra F Fv]
    (Ωv : Set Fv) : Prop :=
  f.Monic ∧ f.Separable ∧ Polynomial.Splits (f.map (algebraMap F Fv)) ∧
    ∀ x : Fv, Polynomial.IsRoot (f.map (algebraMap F Fv)) x → x ∈ Ωv

/-- Definitional unfolding of `IsLocallyTotallySplitIn`. -/
theorem isLocallyTotallySplitIn_def (f : Polynomial F) (Fv : Type*) [Field Fv] [Algebra F Fv]
    (Ωv : Set Fv) :
    IsLocallyTotallySplitIn f Fv Ωv ↔
      f.Monic ∧ f.Separable ∧ Polynomial.Splits (f.map (algebraMap F Fv)) ∧
        ∀ x : Fv, Polynomial.IsRoot (f.map (algebraMap F Fv)) x → x ∈ Ωv := Iff.rfl

/-- The constant polynomial $1$ is locally totally split in every $\Omega_v \subseteq F_v$. -/
@[simp] theorem isLocallyTotallySplitIn_one (Fv : Type*) [Field Fv] [Algebra F Fv] (Ωv : Set Fv) :
    IsLocallyTotallySplitIn (1 : Polynomial F) Fv Ωv :=
  ⟨Polynomial.monic_one, Polynomial.separable_one, by simp, fun _ hx => by simp at hx⟩

/-- A linear polynomial $X - C(a)$ is locally totally split in $\Omega_v$ iff $a \in \Omega_v$. -/
@[simp] theorem isLocallyTotallySplitIn_X_sub_C (a : F) (Fv : Type*) [Field Fv] [Algebra F Fv]
    (Ωv : Set Fv) :
    IsLocallyTotallySplitIn (Polynomial.X - Polynomial.C a) Fv Ωv ↔ algebraMap F Fv a ∈ Ωv := by
  rw [isLocallyTotallySplitIn_def]
  refine ⟨fun h => h.2.2.2 (algebraMap F Fv a) (by simp), fun ha => ?_⟩
  refine ⟨Polynomial.monic_X_sub_C a, Polynomial.separable_X_sub_C, by simp, fun x hx => ?_⟩
  have hxeq : x = algebraMap F Fv a := by simpa [Polynomial.IsRoot.def, sub_eq_zero] using hx
  rwa [hxeq]

/-- The indeterminate $X$ is locally totally split in $\Omega_v$ iff $0 \in \Omega_v$. -/
@[simp] theorem isLocallyTotallySplitIn_X (Fv : Type*) [Field Fv] [Algebra F Fv] (Ωv : Set Fv) :
    IsLocallyTotallySplitIn (Polynomial.X : Polynomial F) Fv Ωv ↔ (0 : Fv) ∈ Ωv := by
  simpa using isLocallyTotallySplitIn_X_sub_C (0 : F) Fv Ωv

/-- Over $\Omega_v = F_v$, `IsLocallyTotallySplitIn` is monicity, separability, and splitting. -/
@[simp] theorem isLocallyTotallySplitIn_univ_iff (f : Polynomial F) (Fv : Type*) [Field Fv]
    [Algebra F Fv] : IsLocallyTotallySplitIn f Fv Set.univ ↔
      f.Monic ∧ f.Separable ∧ Polynomial.Splits (f.map (algebraMap F Fv)) := by
  simp [isLocallyTotallySplitIn_def]

end TotallySplitDefs

section TotallySplitAPI

variable {F : Type*} [Field F] {f g : Polynomial F}
  {Fv : Type*} [Field Fv] [Algebra F Fv] {Ωv Ωv' : Set Fv}

/-- A locally totally split polynomial is monic. -/
theorem IsLocallyTotallySplitIn.monic (hf : IsLocallyTotallySplitIn f Fv Ωv) : f.Monic := hf.1

/-- A locally totally split polynomial is separable. -/
theorem IsLocallyTotallySplitIn.separable (hf : IsLocallyTotallySplitIn f Fv Ωv) : f.Separable :=
  hf.2.1

/-- A locally totally split polynomial splits completely over $F_v$. -/
theorem IsLocallyTotallySplitIn.splits (hf : IsLocallyTotallySplitIn f Fv Ωv) :
    Polynomial.Splits (f.map (algebraMap F Fv)) := hf.2.2.1

/-- Every root in $F_v$ of a locally totally split polynomial belongs to $\Omega_v$. -/
theorem IsLocallyTotallySplitIn.mem_of_isRoot (hf : IsLocallyTotallySplitIn f Fv Ωv) {x : Fv}
    (hx : Polynomial.IsRoot (f.map (algebraMap F Fv)) x) : x ∈ Ωv := hf.2.2.2 x hx

/-- A locally totally split polynomial is nonzero. -/
theorem IsLocallyTotallySplitIn.ne_zero (hf : IsLocallyTotallySplitIn f Fv Ωv) : f ≠ 0 :=
  hf.monic.ne_zero

/-- Monotonicity of `IsLocallyTotallySplitIn` in the target set $\Omega_v$. -/
theorem IsLocallyTotallySplitIn.mono (hf : IsLocallyTotallySplitIn f Fv Ωv) (hsub : Ωv ⊆ Ωv') :
    IsLocallyTotallySplitIn f Fv Ωv' :=
  ⟨hf.monic, hf.separable, hf.splits, fun _ hx => hsub (hf.mem_of_isRoot hx)⟩

/-- Every monic divisor of a locally totally split polynomial is locally totally split. -/
theorem IsLocallyTotallySplitIn.of_dvd (hf : IsLocallyTotallySplitIn f Fv Ωv)
    (hg_monic : g.Monic) (hdvd : g ∣ f) : IsLocallyTotallySplitIn g Fv Ωv := by
  have hdvd_map : g.map (algebraMap F Fv) ∣ f.map (algebraMap F Fv) :=
    Polynomial.map_dvd (algebraMap F Fv) hdvd
  have hmap_ne : f.map (algebraMap F Fv) ≠ 0 := Polynomial.map_ne_zero hf.ne_zero
  refine ⟨hg_monic, hf.separable.of_dvd hdvd, hf.splits.of_dvd hmap_ne hdvd_map, fun x hx => ?_⟩
  rcases hdvd_map with ⟨q, hq⟩
  apply hf.mem_of_isRoot
  rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hx.eq_zero, zero_mul]

/-- The minimal polynomial over $F$ of any root of $f$ is locally totally split in $\Omega_v$. -/
theorem IsLocallyTotallySplitIn.minpoly_of_aeval_eq_zero (hf : IsLocallyTotallySplitIn f Fv Ωv)
    {E : Type*} [Field E] [Algebra F E] {θ : E} (hθ : Polynomial.aeval θ f = 0) :
    IsLocallyTotallySplitIn (minpoly F θ) Fv Ωv :=
  hf.of_dvd (minpoly.monic ⟨f, hf.monic, hθ⟩) (minpoly.dvd F θ hθ)

/-- Coprime products preserve `IsLocallyTotallySplitIn`. -/
theorem IsLocallyTotallySplitIn.mul (hf : IsLocallyTotallySplitIn f Fv Ωv)
    (hg : IsLocallyTotallySplitIn g Fv Ωv) (hcop : IsCoprime f g) :
    IsLocallyTotallySplitIn (f * g) Fv Ωv := by
  refine ⟨hf.monic.mul hg.monic, hf.separable.mul hg.separable hcop, ?_, fun x hx => ?_⟩
  · rw [Polynomial.map_mul]
    exact Polynomial.Splits.mul hf.splits hg.splits
  · rw [Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero] at hx
    exact hx.elim hf.mem_of_isRoot hg.mem_of_isRoot

/-- The root multiset of $f_{F_v}$ has no duplicate roots. -/
theorem IsLocallyTotallySplitIn.nodup_roots_map (hf : IsLocallyTotallySplitIn f Fv Ωv) :
    (f.map (algebraMap F Fv)).roots.Nodup := Polynomial.nodup_roots hf.separable.map

/-- The root multiset of $f_{F_v}$ has cardinality $\deg(f)$. -/
theorem IsLocallyTotallySplitIn.card_roots_map (hf : IsLocallyTotallySplitIn f Fv Ωv) :
    (f.map (algebraMap F Fv)).roots.card = Polynomial.natDegree f := by
  rw [← Polynomial.Splits.natDegree_eq_card_roots hf.splits]
  exact hf.monic.natDegree_map (algebraMap F Fv)

/-- `Polynomial.rootSet f Fv` is contained in $\Omega_v$ when `IsLocallyTotallySplitIn f Fv Ωv`. -/
theorem IsLocallyTotallySplitIn.rootSet_subset (hf : IsLocallyTotallySplitIn f Fv Ωv) :
    f.rootSet Fv ⊆ Ωv := fun _ hx => by
  rw [Polynomial.mem_rootSet_of_ne hf.ne_zero] at hx
  apply hf.mem_of_isRoot
  rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]

/-- **Distinct linear factorization**: $f_{F_v} = \prod_{i < \deg(f)} (X - C(\alpha_i))$ with
$\alpha$ injective and $\alpha_i \in \Omega_v$. -/
theorem IsLocallyTotallySplitIn.exists_linear_factorization
    (hf : IsLocallyTotallySplitIn f Fv Ωv) :
    ∃ α : Fin (Polynomial.natDegree f) → Fv, Function.Injective α ∧
      (∀ i : Fin (Polynomial.natDegree f), α i ∈ Ωv) ∧
      f.map (algebraMap F Fv) =
        ∏ i : Fin (Polynomial.natDegree f), (Polynomial.X - Polynomial.C (α i)) := by
  classical
  let s : Finset Fv := (f.map (algebraMap F Fv)).roots.toFinset
  have hnodup : (f.map (algebraMap F Fv)).roots.Nodup := hf.nodup_roots_map
  have hcard : s.card = Polynomial.natDegree f :=
    (Multiset.toFinset_card_of_nodup hnodup).trans hf.card_roots_map
  let e : Fin (Polynomial.natDegree f) ≃ s :=
    (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  refine ⟨fun i => (e i : Fv), fun _ _ hij => e.injective (Subtype.ext hij), fun i => ?_, ?_⟩
  · have hm : (e i : Fv) ∈ (f.map (algebraMap F Fv)).roots := Multiset.mem_toFinset.mp (e i).2
    exact hf.mem_of_isRoot ((Polynomial.mem_roots (Polynomial.map_ne_zero hf.ne_zero)).mp hm)
  · rw [Polynomial.Splits.eq_prod_roots_of_monic hf.splits (hf.monic.map (algebraMap F Fv))]
    have hsval : s.val = (f.map (algebraMap F Fv)).roots :=
      (Multiset.toFinset_val _).trans hnodup.dedup
    calc
      (Multiset.map (fun a : Fv => Polynomial.X - Polynomial.C a)
          (f.map (algebraMap F Fv)).roots).prod
          = ∏ x ∈ s, (Polynomial.X - Polynomial.C x) := by
            rw [Finset.prod_eq_multiset_prod, hsval]
      _ = ∏ x : s, (Polynomial.X - Polynomial.C (x : Fv)) :=
            (Finset.prod_coe_sort s (fun x => Polynomial.X - Polynomial.C x)).symm
      _ = ∏ i : Fin (Polynomial.natDegree f), (Polynomial.X - Polynomial.C (e i : Fv)) :=
            (Equiv.prod_comp e (fun x : s => Polynomial.X - Polynomial.C (x : Fv))).symm

/-- **Local root image lemma (Moret-Bailly, Section 1)**: every $\iota \colon E \to L$ sends any
root $\theta$ of $f$ in $E$ into `algebraMap Fv L '' Ωv` via a unique local root in $F_v$. -/
theorem IsLocallyTotallySplitIn.aeval_eq_zero_mem_image (hf : IsLocallyTotallySplitIn f Fv Ωv)
    {E : Type*} [Field E] [Algebra F E] {θ : E} (hθ : Polynomial.aeval θ f = 0)
    {L : Type*} [Field L] [Algebra F L] [Algebra Fv L] [IsScalarTower F Fv L] (ι : E →ₐ[F] L) :
    ι θ ∈ algebraMap Fv L '' Ωv ∧
      ∃! r : Fv, Polynomial.IsRoot (f.map (algebraMap F Fv)) r ∧
        r ∈ Ωv ∧ algebraMap Fv L r = ι θ := by
  have haeval_L : Polynomial.aeval (ι θ) f = 0 := by
    rw [Polynomial.aeval_algHom_apply ι θ f, hθ, map_zero]
  have heval_L : Polynomial.eval (ι θ) ((f.map (algebraMap F Fv)).map (algebraMap Fv L)) = 0 := by
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F Fv L, Polynomial.eval_map_algebraMap]
  have hprod := Polynomial.Splits.eq_prod_roots_of_monic hf.splits (hf.monic.map (algebraMap F Fv))
  rw [hprod, Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.eval_multiset_prod,
    Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at heval_L
  rcases heval_L with ⟨r, hr_mem, hr0⟩
  have hsub : ι θ - algebraMap Fv L r = 0 := by simpa using hr0
  have hr_img : algebraMap Fv L r = ι θ := (sub_eq_zero.mp hsub).symm
  have hr_root : Polynomial.IsRoot (f.map (algebraMap F Fv)) r :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hf.ne_zero)).mp hr_mem
  have hr_omega : r ∈ Ωv := hf.mem_of_isRoot hr_root
  refine ⟨⟨r, hr_omega, hr_img⟩, r, ⟨hr_root, hr_omega, hr_img⟩, fun _ hr' => ?_⟩
  exact RingHom.injective (algebraMap Fv L) (hr'.2.2.trans hr_img.symm)

private noncomputable def liftAlgHomToLocalField {E L : Type*} [Field E] [Algebra F E] [Field L]
    [Algebra F L] [Algebra Fv L] [IsScalarTower F Fv L] (ι : E →ₐ[F] L)
    (hrange : ∀ x : E, ι x ∈ Set.range (algebraMap Fv L)) : E →ₐ[F] Fv where
  toFun x := Classical.choose (hrange x)
  map_one' := RingHom.injective (algebraMap Fv L) <| by
    rw [Classical.choose_spec (hrange 1), map_one, map_one]
  map_mul' x y := RingHom.injective (algebraMap Fv L) <| by
    rw [Classical.choose_spec (hrange (x * y)), map_mul, map_mul,
      Classical.choose_spec (hrange x), Classical.choose_spec (hrange y)]
  map_zero' := RingHom.injective (algebraMap Fv L) <| by
    rw [Classical.choose_spec (hrange 0), map_zero, map_zero]
  map_add' x y := RingHom.injective (algebraMap Fv L) <| by
    rw [Classical.choose_spec (hrange (x + y)), map_add, map_add,
      Classical.choose_spec (hrange x), Classical.choose_spec (hrange y)]
  commutes' c := RingHom.injective (algebraMap Fv L) <| by
    rw [Classical.choose_spec (hrange (algebraMap F E c)), AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply F Fv L]

private theorem liftAlgHomToLocalField_comp {E L : Type*} [Field E] [Algebra F E] [Field L]
    [Algebra F L] [Algebra Fv L] [IsScalarTower F Fv L] (ι : E →ₐ[F] L)
    (hrange : ∀ x : E, ι x ∈ Set.range (algebraMap Fv L)) :
    (IsScalarTower.toAlgHom F Fv L).comp (liftAlgHomToLocalField ι hrange) = ι := by
  ext x
  exact Classical.choose_spec (hrange x)

/-- **Simple root-extension local embedding theorem**: if $E = F(\theta)$ for a root $\theta$ of
$f$, every $\iota \colon E \to L$ sends $\theta$ into `algebraMap Fv L '' Ωv` and factors uniquely
through $F_v$. -/
theorem IsLocallyTotallySplitIn.adjoin_root_embedding_subset
    (hf : IsLocallyTotallySplitIn f Fv Ωv) {E : Type*} [Field E] [Algebra F E] {θ : E}
    (hθ : Polynomial.aeval θ f = 0) (hgen : IntermediateField.adjoin F ({θ} : Set E) = ⊤)
    {L : Type*} [Field L] [Algebra F L] [Algebra Fv L] [IsScalarTower F Fv L] (ι : E →ₐ[F] L) :
    ι θ ∈ algebraMap Fv L '' Ωv ∧ (∀ x : E, ι x ∈ algebraMap Fv L '' Set.univ) ∧
      ∃! ι₀ : E →ₐ[F] Fv, (IsScalarTower.toAlgHom F Fv L).comp ι₀ = ι ∧ ι₀ θ ∈ Ωv := by
  have hθ_img : ι θ ∈ algebraMap Fv L '' Ωv := (hf.aeval_eq_zero_mem_image hθ ι).1
  let Kloc : IntermediateField F L := (IsScalarTower.toAlgHom F Fv L).fieldRange
  have htop_le : (⊤ : IntermediateField F E) ≤ Kloc.comap ι := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    rcases hθ_img with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  have hrange : ∀ x : E, ι x ∈ Set.range (algebraMap Fv L) := fun x =>
    htop_le (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField F E))
  let ι₀ : E →ₐ[F] Fv := liftAlgHomToLocalField ι hrange
  have hcomp : (IsScalarTower.toAlgHom F Fv L).comp ι₀ = ι := liftAlgHomToLocalField_comp ι hrange
  have hι₀_θ : ι₀ θ ∈ Ωv := by
    rcases hθ_img with ⟨r, hr_mem, hr_eq⟩
    have heq : algebraMap Fv L (ι₀ θ) = algebraMap Fv L r :=
      (DFunLike.congr_fun hcomp θ).trans hr_eq.symm
    rwa [RingHom.injective (algebraMap Fv L) heq]
  refine ⟨hθ_img, fun x => by simpa [Set.image_univ] using hrange x, ι₀, ⟨hcomp, hι₀_θ⟩, ?_⟩
  intro ι₁ hι₁
  ext x
  exact RingHom.injective (algebraMap Fv L)
    ((DFunLike.congr_fun hι₁.1 x).trans (DFunLike.congr_fun hcomp x).symm)

/-- **Splitting field local embedding factorization (Moret-Bailly, Section 1)**: for any splitting
field $E$ of $f$, every $\iota \colon E \to L$ sends `f.rootSet E` into `algebraMap Fv L '' Ωv`,
maps $E$ into `algebraMap Fv L '' Set.univ`, and factors uniquely through $F_v$. -/
theorem IsLocallyTotallySplitIn.isSplittingField_embedding_subset
    (hf : IsLocallyTotallySplitIn f Fv Ωv)
    {E : Type*} [Field E] [Algebra F E] [Polynomial.IsSplittingField F E f]
    {L : Type*} [Field L] [Algebra F L] [Algebra Fv L] [IsScalarTower F Fv L] (ι : E →ₐ[F] L) :
    (∀ θ ∈ f.rootSet E, ι θ ∈ algebraMap Fv L '' Ωv) ∧
      (∀ x : E, ι x ∈ algebraMap Fv L '' Set.univ) ∧
      ∃! ι₀ : E →ₐ[F] Fv, (IsScalarTower.toAlgHom F Fv L).comp ι₀ = ι := by
  have hroots : ∀ θ ∈ f.rootSet E, ι θ ∈ algebraMap Fv L '' Ωv := fun θ hθ =>
    (hf.aeval_eq_zero_mem_image (Polynomial.mem_rootSet.mp hθ).2 ι).1
  let Sloc : Subalgebra F L := (IsScalarTower.toAlgHom F Fv L).range
  have hadj : (⊤ : Subalgebra F E) ≤ Sloc.comap ι := by
    rw [← Polynomial.IsSplittingField.adjoin_rootSet E f, Algebra.adjoin_le_iff]
    intro θ hθ
    rcases hroots θ hθ with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  have hrange : ∀ x : E, ι x ∈ Set.range (algebraMap Fv L) := fun x =>
    hadj (Algebra.mem_top : x ∈ (⊤ : Subalgebra F E))
  let ι₀ : E →ₐ[F] Fv := liftAlgHomToLocalField ι hrange
  have hcomp : (IsScalarTower.toAlgHom F Fv L).comp ι₀ = ι := liftAlgHomToLocalField_comp ι hrange
  refine ⟨hroots, fun x => by simpa [Set.image_univ] using hrange x, ι₀, hcomp, fun ι₁ hι₁ => ?_⟩
  ext x
  exact RingHom.injective (algebraMap Fv L)
    ((DFunLike.congr_fun hι₁ x).trans (DFunLike.congr_fun hcomp x).symm)

/-- **Canonical `Polynomial.SplittingField` local embedding specialization**. -/
theorem IsLocallyTotallySplitIn.splittingField_embedding_subset
    (hf : IsLocallyTotallySplitIn f Fv Ωv)
    {L : Type*} [Field L] [Algebra F L] [Algebra Fv L] [IsScalarTower F Fv L]
    (ι : Polynomial.SplittingField f →ₐ[F] L) :
    (∀ θ ∈ f.rootSet (Polynomial.SplittingField f), ι θ ∈ algebraMap Fv L '' Ωv) ∧
      (∀ x : Polynomial.SplittingField f, ι x ∈ algebraMap Fv L '' Set.univ) ∧
      ∃! ι₀ : Polynomial.SplittingField f →ₐ[F] Fv,
        (IsScalarTower.toAlgHom F Fv L).comp ι₀ = ι :=
  hf.isSplittingField_embedding_subset ι

/-- Existence of a local $F$-algebra embedding $E \to F_v$ for any splitting field $E$ of $f$. -/
theorem IsLocallyTotallySplitIn.exists_splittingField_algHom (hf : IsLocallyTotallySplitIn f Fv Ωv)
    (E : Type*) [Field E] [Algebra F E] [Polynomial.IsSplittingField F E f] :
    ∃ ι₀ : E →ₐ[F] Fv, ∀ θ ∈ f.rootSet E, ι₀ θ ∈ Ωv := by
  refine ⟨Polynomial.IsSplittingField.lift E f hf.splits, fun θ hθ => hf.mem_of_isRoot ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply,
    (Polynomial.mem_rootSet.mp hθ).2, map_zero]

end TotallySplitAPI

/-! ### 2. Coordinate Slices, Smooth Hypersurface Points, and Standard-Smooth Jacobian Charts -/

section CoordSliceSemiring

variable {R σ : Type*} [CommSemiring R] [DecidableEq σ]

/-- Univariate coordinate slice of $g \in R[X_i]_{i \in \sigma}$ along $j$ through $b$. -/
@[expose]
noncomputable def coordSlice (g : MvPolynomial σ R) (b : σ → R) (j : σ) : Polynomial R :=
  MvPolynomial.eval₂ Polynomial.C (Function.update (fun k => Polynomial.C (b k)) j Polynomial.X) g

/-- Definitional unfolding of `coordSlice`. -/
theorem coordSlice_def (g : MvPolynomial σ R) (b : σ → R) (j : σ) :
    coordSlice g b j = MvPolynomial.eval₂ Polynomial.C
      (Function.update (fun k => Polynomial.C (b k)) j Polynomial.X) g := rfl

/-- Coordinate slice of a constant multivariate polynomial. -/
@[simp] theorem coordSlice_C (c : R) (b : σ → R) (j : σ) :
    coordSlice (MvPolynomial.C c) b j = Polynomial.C c := by simp [coordSlice_def]

/-- Additivity of `coordSlice`. -/
@[simp] theorem coordSlice_add (g₁ g₂ : MvPolynomial σ R) (b : σ → R) (j : σ) :
    coordSlice (g₁ + g₂) b j = coordSlice g₁ b j + coordSlice g₂ b j := by simp [coordSlice_def]

/-- Multiplicativity of `coordSlice`. -/
@[simp] theorem coordSlice_mul (g₁ g₂ : MvPolynomial σ R) (b : σ → R) (j : σ) :
    coordSlice (g₁ * g₂) b j = coordSlice g₁ b j * coordSlice g₂ b j := by simp [coordSlice_def]

/-- Coordinate slice of the active variable $X_j$ is $X$. -/
@[simp] theorem coordSlice_X_self (b : σ → R) (j : σ) :
    coordSlice (MvPolynomial.X j) b j = Polynomial.X := by simp [coordSlice_def]

/-- Coordinate slice of a passive variable $X_k$ ($k \ne j$) is $C(b_k)$. -/
@[simp] theorem coordSlice_X_of_ne (b : σ → R) {k j : σ} (hk : k ≠ j) :
    coordSlice (MvPolynomial.X k) b j = Polynomial.C (b k) := by simp [coordSlice_def, hk]

/-- Updating $b$ at the active coordinate $j$ leaves `coordSlice g b j` unchanged. -/
@[simp] theorem coordSlice_update_self (g : MvPolynomial σ R) (b : σ → R) (j : σ) (y : R) :
    coordSlice g (Function.update b j y) j = coordSlice g b j := by
  simp only [coordSlice_def]
  congr 1
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [hkj]

/-- Evaluating `coordSlice g b j` at $y$ equals evaluating $g$ at `Function.update b j y`. -/
theorem eval_coordSlice (g : MvPolynomial σ R) (b : σ → R) (j : σ) (y : R) :
    Polynomial.eval y (coordSlice g b j) = MvPolynomial.eval (Function.update b j y) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    rw [coordSlice_mul, Polynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X, ih]
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [hkj]

/-- Algebra evaluation of `coordSlice g b j` at $y$ equals `eval (Function.update b j y) g`. -/
theorem aeval_coordSlice (g : MvPolynomial σ R) (b : σ → R) (j : σ) (y : R) :
    Polynomial.aeval y (coordSlice g b j) = MvPolynomial.eval (Function.update b j y) g := by
  simp [eval_coordSlice]

end CoordSliceSemiring

section CoordSliceRing

variable {R σ : Type*} [CommRing R] [DecidableEq σ]

/-- Subtraction compatibility of `coordSlice`. -/
@[simp] theorem coordSlice_sub (g₁ g₂ : MvPolynomial σ R) (b : σ → R) (j : σ) :
    coordSlice (g₁ - g₂) b j = coordSlice g₁ b j - coordSlice g₂ b j := by simp [coordSlice_def]

/-- Formal differentiation of `coordSlice g b j` commutes with `MvPolynomial.pderiv j g`. -/
theorem derivative_coordSlice (g : MvPolynomial σ R) (b : σ → R) (j : σ) :
    Polynomial.derivative (coordSlice g b j) = coordSlice (MvPolynomial.pderiv j g) b j := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [coordSlice_def]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    rw [coordSlice_mul, Polynomial.derivative_mul, ih, MvPolynomial.pderiv_mul, coordSlice_add,
      coordSlice_mul, coordSlice_mul]
    by_cases hkj : k = j
    · subst hkj
      simp [coordSlice_def]
    · simp [hkj, coordSlice_def]

/-- Evaluating `(coordSlice g b j).derivative` at $y$ gives $(\partial_j g)(b[j \mapsto y])$. -/
theorem eval_derivative_coordSlice (g : MvPolynomial σ R) (b : σ → R) (j : σ) (y : R) :
    Polynomial.eval y (Polynomial.derivative (coordSlice g b j)) =
      MvPolynomial.eval (Function.update b j y) (MvPolynomial.pderiv j g) := by
  rw [derivative_coordSlice, eval_coordSlice]

end CoordSliceRing

section SmoothHypersurface

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Smoothness of $a \in R^m$ on $V(g)$ at $j$: $g(a) = 0$ and $(\partial_j g)(a) \in R^\times$. -/
def IsSmoothHypersurfacePoint (g : MvPolynomial (Fin m) R) (a : Fin m → R) (j : Fin m) : Prop :=
  MvPolynomial.eval a g = 0 ∧ IsUnit (MvPolynomial.eval a (MvPolynomial.pderiv j g))

/-- Definitional unfolding of `IsSmoothHypersurfacePoint`. -/
theorem isSmoothHypersurfacePoint_def (g : MvPolynomial (Fin m) R) (a : Fin m → R) (j : Fin m) :
    IsSmoothHypersurfacePoint g a j ↔
      MvPolynomial.eval a g = 0 ∧ IsUnit (MvPolynomial.eval a (MvPolynomial.pderiv j g)) := Iff.rfl

/-- A smooth hypersurface point satisfies $g(a) = 0$. -/
theorem IsSmoothHypersurfacePoint.eval_eq_zero {g : MvPolynomial (Fin m) R} {a : Fin m → R}
    {j : Fin m} (ha : IsSmoothHypersurfacePoint g a j) : MvPolynomial.eval a g = 0 := ha.1

/-- At a smooth hypersurface point along $j$, $(\partial_j g)(a)$ is a unit in $R$. -/
theorem IsSmoothHypersurfacePoint.isUnit_eval_pderiv {g : MvPolynomial (Fin m) R} {a : Fin m → R}
    {j : Fin m} (ha : IsSmoothHypersurfacePoint g a j) :
    IsUnit (MvPolynomial.eval a (MvPolynomial.pderiv j g)) := ha.2

/-- Smoothness on the coordinate hyperplane $X_j = 0$ holds iff $a_j = 0$. -/
@[simp] theorem isSmoothHypersurfacePoint_X (a : Fin m → R) (j : Fin m) :
    IsSmoothHypersurfacePoint (MvPolynomial.X j) a j ↔ a j = 0 := by
  simp [IsSmoothHypersurfacePoint]

/-- Smoothness on the translated hyperplane $X_j - c = 0$ holds iff $a_j = c$. -/
@[simp] theorem isSmoothHypersurfacePoint_X_sub_C (c : R) (a : Fin m → R) (j : Fin m) :
    IsSmoothHypersurfacePoint (MvPolynomial.X j - MvPolynomial.C c) a j ↔ a j = c := by
  simp [IsSmoothHypersurfacePoint, sub_eq_zero]

/-- Base change of a smooth hypersurface point along a ring map $\varphi \colon R \to S$. -/
theorem IsSmoothHypersurfacePoint.map {S : Type*} [CommRing S] (φ : R →+* S)
    {g : MvPolynomial (Fin m) R} {a : Fin m → R} {j : Fin m}
    (ha : IsSmoothHypersurfacePoint g a j) :
    IsSmoothHypersurfacePoint (MvPolynomial.map φ g) (φ ∘ a) j := by
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp, ha.eval_eq_zero, map_zero]
  · rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp]
    exact ha.isUnit_eval_pderiv.map φ

/-- **Jacobian localization section criterion**: `IsSmoothHypersurfacePoint g a j` holds iff the
Jacobian localization chart admits an $R$-algebra map to $R$ sending $X_k \mapsto a_k$. -/
theorem isSmoothHypersurfacePoint_iff_exists_chart_algHom
    (g : MvPolynomial (Fin m) R) (a : Fin m → R) (j : Fin m) :
    IsSmoothHypersurfacePoint g a j ↔
      ∃ σ : Localization.Away
          (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g)) →ₐ[R] R,
        ∀ k : Fin m, σ (algebraMap (MvPolynomial (Fin m) R ⧸ Ideal.span {g}) _
          (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.X k))) = a k := by
  let Q := MvPolynomial (Fin m) R ⧸ Ideal.span {g}
  let d : Q := Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g)
  let A := Localization.Away d
  refine ⟨fun ha => ?_, fun ⟨σ, hσ⟩ => ?_⟩
  · have hker : Ideal.span {g} ≤ RingHom.ker (MvPolynomial.aeval a).toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simpa using ha.eval_eq_zero
    let φQ : Q →ₐ[R] R :=
      Ideal.Quotient.liftₐ (Ideal.span {g}) (MvPolynomial.aeval a) (fun _ hx => hker hx)
    have hd_unit : IsUnit (φQ d) := by
      change IsUnit (MvPolynomial.aeval a (MvPolynomial.pderiv j g))
      simpa using ha.isUnit_eval_pderiv
    let σR : A →+* R := IsLocalization.Away.lift d (S := A) hd_unit
    let σ : A →ₐ[R] R :=
      { σR with
        commutes' r := by
          change σR (algebraMap R A r) = r
          rw [IsScalarTower.algebraMap_apply R Q A, IsLocalization.Away.lift_eq]
          exact φQ.commutes r }
    refine ⟨σ, fun k => ?_⟩
    change σR (algebraMap Q A (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.X k))) = a k
    rw [IsLocalization.Away.lift_eq]
    exact MvPolynomial.aeval_X a k
  · let ψ : MvPolynomial (Fin m) R →ₐ[R] R :=
      σ.comp ((IsScalarTower.toAlgHom R Q A).comp (Ideal.Quotient.mkₐ R (Ideal.span {g})))
    have hψ : ψ = MvPolynomial.aeval a := by
      apply MvPolynomial.algHom_ext
      intro k
      change σ (algebraMap Q A (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.X k))) =
        MvPolynomial.aeval a (MvPolynomial.X k)
      rw [hσ k, MvPolynomial.aeval_X]
    have hg0 : MvPolynomial.eval a g = 0 := by
      have hmk0 : Ideal.Quotient.mk (Ideal.span {g}) g = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
      have hψg : ψ g = 0 := by
        change σ (algebraMap Q A (Ideal.Quotient.mk (Ideal.span {g}) g)) = 0
        rw [hmk0, map_zero, map_zero]
      have haev : MvPolynomial.aeval a g = 0 := hψ ▸ hψg
      simpa using haev
    have hunitR : IsUnit (ψ (MvPolynomial.pderiv j g)) :=
      (IsLocalization.Away.algebraMap_isUnit d).map σ.toRingHom
    rw [hψ] at hunitR
    exact ⟨hg0, by simpa using hunitR⟩

/-- **Standard-smooth Jacobian chart theorem**: a smooth point $a \in R^m$ along $j$ induces a
unique $R$-algebra section on the standard-smooth Jacobian chart of relative dimension $m - 1$. -/
theorem IsSmoothHypersurfacePoint.standardSmooth_chart_and_section
    {g : MvPolynomial (Fin m) R} {a : Fin m → R} {j : Fin m}
    (ha : IsSmoothHypersurfacePoint g a j) :
    Algebra.IsStandardSmoothOfRelativeDimension (m - 1) R
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g))) ∧
    ∃! σ : Localization.Away
        (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g)) →ₐ[R] R,
      ∀ k : Fin m, σ (algebraMap (MvPolynomial (Fin m) R ⧸ Ideal.span {g}) _
        (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.X k))) = a k := by
  have hsmooth : Algebra.IsStandardSmoothOfRelativeDimension (m - 1) R
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g))) := by
    simpa [Fintype.card_fin] using
      MvPolynomial.isStandardSmoothOfRelativeDimension_localizationAway_pderiv g j
  rcases (isSmoothHypersurfacePoint_iff_exists_chart_algHom g a j).mp ha with ⟨σ, hσ⟩
  refine ⟨hsmooth, σ, hσ, fun σ' hσ' => ?_⟩
  apply AlgHom.toRingHom_injective
  let Q := MvPolynomial (Fin m) R ⧸ Ideal.span {g}
  let d : Q := Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g)
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  apply Ideal.Quotient.ringHom_ext
  have halg : (σ'.comp ((IsScalarTower.toAlgHom R Q (Localization.Away d)).comp
      (Ideal.Quotient.mkₐ R (Ideal.span {g})))) =
      (σ.comp ((IsScalarTower.toAlgHom R Q (Localization.Away d)).comp
      (Ideal.Quotient.mkₐ R (Ideal.span {g})))) := by
    apply MvPolynomial.algHom_ext
    intro k
    change σ' (algebraMap Q (Localization.Away d)
        (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.X k))) =
      σ (algebraMap Q (Localization.Away d)
        (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.X k)))
    rw [hσ' k, hσ k]
  exact congrArg AlgHom.toRingHom halg

end SmoothHypersurface

/-! ### 3. Ultrametric Estimates and the $p$-adic Implicit Hensel Neighborhood Theorem -/

/-- The ring of $p$-adic integers $\mathbb{Z}_p$ is a Henselian local ring. -/
theorem henselianLocalRing_padicInt (p : ℕ) [Fact p.Prime] : HenselianLocalRing ℤ_[p] where
  is_henselian f _ a₀ hf hd := by
    have hf_lt : ‖f.aeval a₀‖ < 1 := by
      have hnu : ¬ IsUnit (f.eval a₀) :=
        mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hf)
      rwa [PadicInt.not_isUnit_iff, ← Polynomial.coe_aeval_eq_eval] at hnu
    have hd_eq : ‖f.derivative.aeval a₀‖ = 1 := by
      rw [Polynomial.coe_aeval_eq_eval]
      exact PadicInt.isUnit_iff.mp hd
    have hnorm : ‖f.aeval a₀‖ < ‖f.derivative.aeval a₀‖ ^ 2 := by rwa [hd_eq, one_pow]
    rcases hensels_lemma hnorm with ⟨z, hz0, hz_lt, _, _⟩
    refine ⟨z, by simpa [Polynomial.IsRoot.def] using hz0, ?_⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.not_isUnit_iff]
    rwa [hd_eq] at hz_lt

section PadicHenselLifting

variable {p : ℕ} [hp : Fact p.Prime]

/-- Strict ultrametric Lipschitz bound for multivariate polynomials over $\mathbb{Z}_p$. -/
theorem padicInt_mvPolynomial_eval_sub_lt {σ : Type*} (g : MvPolynomial σ ℤ_[p]) {a b : σ → ℤ_[p]}
    {δ : ℝ} (hδ : 0 < δ) (hab : ∀ k : σ, ‖b k - a k‖ < δ) :
    ‖MvPolynomial.eval b g - MvPolynomial.eval a g‖ < δ := by
  induction g using MvPolynomial.induction_on with
  | C c => simpa using hδ
  | add g₁ g₂ ih₁ ih₂ =>
    have hs : MvPolynomial.eval b (g₁ + g₂) - MvPolynomial.eval a (g₁ + g₂) =
        (MvPolynomial.eval b g₁ - MvPolynomial.eval a g₁) +
          (MvPolynomial.eval b g₂ - MvPolynomial.eval a g₂) := by simp [add_sub_add_comm]
    rw [hs]
    exact (PadicInt.nonarchimedean _ _).trans_lt (max_lt ih₁ ih₂)
  | mul_X g₁ k ih =>
    have hs : MvPolynomial.eval b (g₁ * MvPolynomial.X k) -
        MvPolynomial.eval a (g₁ * MvPolynomial.X k) =
        (MvPolynomial.eval b g₁ - MvPolynomial.eval a g₁) * b k +
          MvPolynomial.eval a g₁ * (b k - a k) := by
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      ring
    rw [hs]
    refine (PadicInt.nonarchimedean _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one (b k)) (norm_nonneg _)).trans_lt
        (by simpa using ih)
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)).trans_lt
        (by simpa using hab k)

private theorem padicInt_norm_eq_of_sub_lt {x y : ℤ_[p]} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [← add_sub_cancel y x, PadicInt.norm_add_eq_max_of_ne (ne_of_gt h)]
  exact max_eq_left_of_lt h

/-- **Exact quantitative Hensel residual norm identity**: $\|y - a_0\| = \|F(a_0)\|$ whenever
$\|F'(a_0)\| = 1$, $F(y) = 0$, and $\|y - a_0\| < 1$ in $\mathbb{Z}_p$. -/
theorem padicInt_hensel_root_norm_eq (F : Polynomial ℤ_[p]) {y a₀ : ℤ_[p]}
    (hy : F.eval y = 0) (hdist : ‖y - a₀‖ < 1) (hderiv : ‖F.derivative.eval a₀‖ = 1) :
    ‖y - a₀‖ = ‖F.eval a₀‖ := by
  rcases F.binomExpansion a₀ (y - a₀) with ⟨q, hq⟩
  rw [add_sub_cancel a₀ y, hy] at hq
  have hlin : -F.eval a₀ = (F.derivative.eval a₀ + q * (y - a₀)) * (y - a₀) := by
    linear_combination hq
  have hrem_lt : ‖q * (y - a₀)‖ < ‖F.derivative.eval a₀‖ := by
    rw [norm_mul, hderiv]
    exact (mul_le_mul_of_nonneg_right (PadicInt.norm_le_one q) (norm_nonneg _)).trans_lt
      (by simpa using hdist)
  have hunit_norm : ‖F.derivative.eval a₀ + q * (y - a₀)‖ = 1 :=
    (padicInt_norm_eq_of_sub_lt (x := F.derivative.eval a₀ + q * (y - a₀))
      (y := F.derivative.eval a₀) (by simpa using hrem_lt)).trans hderiv
  calc
    ‖y - a₀‖ = ‖F.derivative.eval a₀ + q * (y - a₀)‖ * ‖y - a₀‖ := by rw [hunit_norm, one_mul]
    _ = ‖(F.derivative.eval a₀ + q * (y - a₀)) * (y - a₀)‖ := (norm_mul _ _).symm
    _ = ‖-F.eval a₀‖ := by rw [← hlin]
    _ = ‖F.eval a₀‖ := norm_neg _

/-- Over $\mathbb{Z}_p$, smoothness at $a$ along $j$ is $g(a) = 0$ and $\|(\partial_j g)(a)\| = 1$.
-/
theorem isSmoothHypersurfacePoint_padicInt_iff {m : ℕ} (g : MvPolynomial (Fin m) ℤ_[p])
    (a : Fin m → ℤ_[p]) (j : Fin m) :
    IsSmoothHypersurfacePoint g a j ↔
      MvPolynomial.eval a g = 0 ∧ ‖MvPolynomial.eval a (MvPolynomial.pderiv j g)‖ = 1 := by
  rw [isSmoothHypersurfacePoint_def, PadicInt.isUnit_iff]

/-- **Implicit Hensel Hypersurface Theorem (open unit polydisk form)**: at a smooth point
$a \in \mathbb{Z}_p^m$ of $g$ along $j$, every $b$ with $\|b_k - a_k\| < 1$ ($k \ne j$) admits a
unique lift $y \in \mathbb{Z}_p$ in $\|y - a_j\| < 1$ solving $g(b[j \mapsto y]) = 0$, with
$\|y - a_j\| = \|g(b[j \mapsto a_j])\|$ and $b[j \mapsto y]$ smooth. -/
theorem implicit_hensel_hypersurface_open_ball {m : ℕ} (g : MvPolynomial (Fin m) ℤ_[p])
    (a : Fin m → ℤ_[p]) (j : Fin m) (ha_eval : MvPolynomial.eval a g = 0)
    (ha_deriv : ‖MvPolynomial.eval a (MvPolynomial.pderiv j g)‖ = 1)
    (b : Fin m → ℤ_[p]) (hb : ∀ k : Fin m, k ≠ j → ‖b k - a k‖ < 1) :
    ∃ y : ℤ_[p], MvPolynomial.eval (Function.update b j y) g = 0 ∧ ‖y - a j‖ < 1 ∧
      ‖y - a j‖ = ‖MvPolynomial.eval (Function.update b j (a j)) g‖ ∧
      IsSmoothHypersurfacePoint g (Function.update b j y) j ∧
      ∀ y' : ℤ_[p], MvPolynomial.eval (Function.update b j y') g = 0 →
        ‖y' - a j‖ < 1 → y' = y := by
  let b₀ : Fin m → ℤ_[p] := Function.update b j (a j)
  have hb₀ : ∀ k : Fin m, ‖b₀ k - a k‖ < 1 := fun k => by
    by_cases hkj : k = j
    · subst hkj
      simp [b₀]
    · simpa [b₀, hkj] using hb k hkj
  have hg_b₀ : ‖MvPolynomial.eval b₀ g‖ < 1 := by
    simpa [ha_eval] using padicInt_mvPolynomial_eval_sub_lt g zero_lt_one hb₀
  have hderiv_diff : ‖MvPolynomial.eval b₀ (MvPolynomial.pderiv j g) -
      MvPolynomial.eval a (MvPolynomial.pderiv j g)‖ <
      ‖MvPolynomial.eval a (MvPolynomial.pderiv j g)‖ := by
    rw [ha_deriv]
    exact padicInt_mvPolynomial_eval_sub_lt (MvPolynomial.pderiv j g) zero_lt_one hb₀
  have hderiv_b₀ : ‖MvPolynomial.eval b₀ (MvPolynomial.pderiv j g)‖ = 1 :=
    (padicInt_norm_eq_of_sub_lt hderiv_diff).trans ha_deriv
  let F : Polynomial ℤ_[p] := coordSlice g b j
  have hF_aeval : ‖F.aeval (a j)‖ < 1 := by rwa [aeval_coordSlice]
  have hF_deriv : ‖F.derivative.aeval (a j)‖ = 1 := by
    rw [Polynomial.coe_aeval_eq_eval, eval_derivative_coordSlice]
    exact hderiv_b₀
  have hhensel_cond : ‖F.aeval (a j)‖ < ‖F.derivative.aeval (a j)‖ ^ 2 := by
    rwa [hF_deriv, one_pow]
  rcases hensels_lemma hhensel_cond with ⟨y, hy_zero, hy_lt, hy_deriv_eq, hy_uniq⟩
  have hy_eval_g : MvPolynomial.eval (Function.update b j y) g = 0 := by
    rwa [aeval_coordSlice] at hy_zero
  have hy_lt_one : ‖y - a j‖ < 1 := by rwa [hF_deriv] at hy_lt
  have hy_norm_eq : ‖y - a j‖ = ‖MvPolynomial.eval (Function.update b j (a j)) g‖ := by
    rw [padicInt_hensel_root_norm_eq F (by simpa using hy_zero) hy_lt_one
      (by simpa using hF_deriv), eval_coordSlice]
  have hy_smooth : IsSmoothHypersurfacePoint g (Function.update b j y) j := by
    rw [isSmoothHypersurfacePoint_padicInt_iff]
    refine ⟨hy_eval_g, ?_⟩
    rw [← eval_derivative_coordSlice, ← Polynomial.coe_aeval_eq_eval, hy_deriv_eq, hF_deriv]
  refine ⟨y, hy_eval_g, hy_lt_one, hy_norm_eq, hy_smooth, fun y' hy'_eval hy'_lt => ?_⟩
  apply hy_uniq y'
  · rwa [aeval_coordSlice]
  · rwa [hF_deriv]

/-- **Implicit Hensel Hypersurface Neighborhood Theorem (HSBT 2010, Lemma 1.3)**: for $r \ge 1$,
every $b \in \mathbb{Z}_p^m$ with $\|b_k - a_k\| < p^{-r}$ ($k \ne j$) lifts uniquely in
$\|y - a_j\| < 1$ to $y \in \mathbb{Z}_p$ with $g(b[j \mapsto y]) = 0$,
$\|y - a_j\| \le \|g(b[j \mapsto a_j])\| < p^{-r}$, and $b[j \mapsto y]$ smooth on $V(g)$. -/
theorem implicit_hensel_hypersurface_neighborhood {m : ℕ} (g : MvPolynomial (Fin m) ℤ_[p])
    (a : Fin m → ℤ_[p]) (j : Fin m) (ha_eval : MvPolynomial.eval a g = 0)
    (ha_deriv : ‖MvPolynomial.eval a (MvPolynomial.pderiv j g)‖ = 1) {r : ℕ} (hr : 1 ≤ r)
    (b : Fin m → ℤ_[p]) (hb : ∀ k : Fin m, k ≠ j → ‖b k - a k‖ < (p : ℝ) ^ (-(r : ℤ))) :
    ∃ y : ℤ_[p], MvPolynomial.eval (Function.update b j y) g = 0 ∧ ‖y - a j‖ < 1 ∧
      ‖y - a j‖ ≤ ‖MvPolynomial.eval (Function.update b j (a j)) g‖ ∧
      ‖y - a j‖ < (p : ℝ) ^ (-(r : ℤ)) ∧
      IsSmoothHypersurfacePoint g (Function.update b j y) j ∧
      ∀ y' : ℤ_[p], MvPolynomial.eval (Function.update b j y') g = 0 →
        ‖y' - a j‖ < 1 → y' = y := by
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hrad_lt_one : (p : ℝ) ^ (-(r : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp_gt_one (by omega)
  have hrad_pos : 0 < (p : ℝ) ^ (-(r : ℤ)) := zpow_pos (zero_lt_one.trans hp_gt_one) _
  rcases implicit_hensel_hypersurface_open_ball g a j ha_eval ha_deriv b
      (fun k hk => (hb k hk).trans hrad_lt_one)
    with ⟨y, hy_eval, hy_lt_one, hy_norm_eq, hy_smooth, hy_uniq⟩
  have hb₀_rad : ∀ k : Fin m, ‖Function.update b j (a j) k - a k‖ < (p : ℝ) ^ (-(r : ℤ)) := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      simpa using hrad_pos
    · simpa [hkj] using hb k hkj
  have hg_rad : ‖MvPolynomial.eval (Function.update b j (a j)) g‖ < (p : ℝ) ^ (-(r : ℤ)) := by
    simpa [ha_eval] using padicInt_mvPolynomial_eval_sub_lt g hrad_pos hb₀_rad
  exact ⟨y, hy_eval, hy_lt_one, le_of_eq hy_norm_eq, hy_norm_eq.trans_lt hg_rad,
    hy_smooth, hy_uniq⟩

private theorem padic_tuple_lifts_to_smooth_point {m : ℕ} (g : MvPolynomial (Fin m) ℤ_[p])
    (a : Fin m → ℤ_[p]) (j : Fin m) (ha : IsSmoothHypersurfacePoint g a j) {r : ℕ} (hr : 1 ≤ r)
    (u : Fin m → ℚ_[p]) (hu : ∀ k : Fin m, k ≠ j → ‖u k - (a k : ℚ_[p])‖ < (p : ℝ) ^ (-(r : ℤ))) :
    ∃ y : ℤ_[p], IsSmoothHypersurfacePoint (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) g)
        (Function.update u j (y : ℚ_[p])) j ∧
      ‖(y : ℚ_[p]) - (a j : ℚ_[p])‖ < (p : ℝ) ^ (-(r : ℤ)) ∧
      ∀ y' : ℤ_[p], MvPolynomial.eval (Function.update u j (y' : ℚ_[p]))
          (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) g) = 0 → ‖y' - a j‖ < 1 → y' = y := by
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hrad_lt_one : (p : ℝ) ^ (-(r : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp_gt_one (by omega)
  have hu_int : ∀ k : Fin m, k ≠ j → ‖u k‖ ≤ 1 := fun k hk => by
    have hlt : ‖u k - (a k : ℚ_[p])‖ ≤ 1 := le_of_lt ((hu k hk).trans hrad_lt_one)
    calc
      ‖u k‖ = ‖(u k - (a k : ℚ_[p])) + (a k : ℚ_[p])‖ := by ring_nf
      _ ≤ max ‖u k - (a k : ℚ_[p])‖ ‖(a k : ℚ_[p])‖ := Padic.nonarchimedean _ _
      _ ≤ 1 := max_le hlt (PadicInt.norm_le_one (a k))
  let b : Fin m → ℤ_[p] := fun k => if hk : k = j then a j else Padic.lift (u k) (hu_int k hk)
  have hb_coe : ∀ k : Fin m, k ≠ j → (b k : ℚ_[p]) = u k := fun k hk => by simp [b, hk]
  have hb_dist : ∀ k : Fin m, k ≠ j → ‖b k - a k‖ < (p : ℝ) ^ (-(r : ℤ)) := fun k hk => by
    rw [← PadicInt.norm_coe, PadicInt.coe_sub, hb_coe k hk]
    exact hu k hk
  have ha_pair := (isSmoothHypersurfacePoint_padicInt_iff g a j).mp ha
  rcases implicit_hensel_hypersurface_neighborhood g a j ha_pair.1 ha_pair.2 hr b hb_dist
    with ⟨y, _, _, _, hy_rad, hy_smooth, hy_uniq⟩
  have hpt : ∀ z : ℤ_[p], ((algebraMap ℤ_[p] ℚ_[p]) ∘ Function.update b j z) =
      Function.update u j (z : ℚ_[p]) := fun z => by
    ext k
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [hkj, hb_coe k hkj]
  refine ⟨y, hpt y ▸ hy_smooth.map (algebraMap ℤ_[p] ℚ_[p]), ?_, fun y' hy'_ev hy'_lt => ?_⟩
  · rwa [← PadicInt.coe_sub, PadicInt.norm_coe]
  · apply hy_uniq y' _ hy'_lt
    apply Subtype.ext
    have hev : (MvPolynomial.eval (Function.update b j y') g : ℚ_[p]) =
        MvPolynomial.eval (Function.update u j (y' : ℚ_[p]))
          (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) g) := by
      rw [← hpt y', MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp]
      rfl
    simpa [hev] using hy'_ev

/-- **Global rational approximation lifting to smooth $\mathbb{Q}_p$-points**. -/
theorem rational_approx_lifts_to_smooth_padic_point {m : ℕ} (g : MvPolynomial (Fin m) ℤ_[p])
    (a : Fin m → ℤ_[p]) (j : Fin m) (ha : IsSmoothHypersurfacePoint g a j) {r : ℕ} (hr : 1 ≤ r)
    (q : Fin m → ℚ)
    (hq : ∀ k : Fin m, k ≠ j → ‖(q k : ℚ_[p]) - (a k : ℚ_[p])‖ < (p : ℝ) ^ (-(r : ℤ))) :
    ∃ y : ℤ_[p], IsSmoothHypersurfacePoint (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) g)
        (Function.update (fun k => (q k : ℚ_[p])) j (y : ℚ_[p])) j ∧
      ‖(y : ℚ_[p]) - (a j : ℚ_[p])‖ < (p : ℝ) ^ (-(r : ℤ)) ∧
      ∀ y' : ℤ_[p], MvPolynomial.eval (Function.update (fun k => (q k : ℚ_[p])) j (y' : ℚ_[p]))
          (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) g) = 0 → ‖y' - a j‖ < 1 → y' = y :=
  padic_tuple_lifts_to_smooth_point g a j ha hr (fun k => (q k : ℚ_[p])) hq

/-- **Moret-Bailly / HSBT synthesis**: lifting points of locally totally split extensions
$E/\mathbb{Q}$ approximating a smooth $\mathbb{Z}_p$-point along any $\iota \colon E \to L$. -/
theorem totallySplit_extension_approx_lifts_to_smooth_padic_point {m : ℕ}
    {f : Polynomial ℚ} {Ωv : Set ℚ_[p]} (hf : IsLocallyTotallySplitIn f ℚ_[p] Ωv)
    {E : Type*} [Field E] [Algebra ℚ E] [Polynomial.IsSplittingField ℚ E f]
    {L : Type*} [Field L] [Algebra ℚ L] [Algebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    (ι : E →ₐ[ℚ] L) (g : MvPolynomial (Fin m) ℤ_[p]) (a : Fin m → ℤ_[p]) (j : Fin m)
    (ha : IsSmoothHypersurfacePoint g a j) {r : ℕ} (hr : 1 ≤ r) (x : Fin m → E)
    (hx : ∀ ι₀ : E →ₐ[ℚ] ℚ_[p], (IsScalarTower.toAlgHom ℚ ℚ_[p] L).comp ι₀ = ι →
      ∀ k : Fin m, k ≠ j → ‖ι₀ (x k) - (a k : ℚ_[p])‖ < (p : ℝ) ^ (-(r : ℤ))) :
    ∃ (ι₀ : E →ₐ[ℚ] ℚ_[p]) (y : ℤ_[p]),
      (IsScalarTower.toAlgHom ℚ ℚ_[p] L).comp ι₀ = ι ∧ (∀ θ ∈ f.rootSet E, ι₀ θ ∈ Ωv) ∧
      ‖(y : ℚ_[p]) - (a j : ℚ_[p])‖ < (p : ℝ) ^ (-(r : ℤ)) ∧
      IsSmoothHypersurfacePoint (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) g)
        (Function.update (fun k => ι₀ (x k)) j (y : ℚ_[p])) j ∧
      IsSmoothHypersurfacePoint
        (MvPolynomial.map (algebraMap ℚ_[p] L) (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) g))
        (Function.update (fun k => ι (x k)) j (algebraMap ℚ_[p] L (y : ℚ_[p]))) j := by
  rcases (hf.isSplittingField_embedding_subset ι).2.2 with ⟨ι₀, hcomp, _⟩
  have hroots_L := (hf.isSplittingField_embedding_subset ι).1
  have hroots_qp : ∀ θ ∈ f.rootSet E, ι₀ θ ∈ Ωv := fun θ hθ => by
    rcases hroots_L θ hθ with ⟨w, hw_mem, hw_eq⟩
    have heq : ι₀ θ = w := RingHom.injective (algebraMap ℚ_[p] L)
      ((DFunLike.congr_fun hcomp θ).trans hw_eq.symm)
    rwa [heq]
  rcases padic_tuple_lifts_to_smooth_point g a j ha hr (fun k => ι₀ (x k)) (hx ι₀ hcomp)
    with ⟨y, hsmooth_qp, hy_rad, _⟩
  have hpt_L : ((algebraMap ℚ_[p] L) ∘ Function.update (fun k => ι₀ (x k)) j (y : ℚ_[p])) =
      Function.update (fun k => ι (x k)) j (algebraMap ℚ_[p] L (y : ℚ_[p])) := by
    ext k
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp only [Function.comp_apply, Function.update_of_ne hkj]
      exact DFunLike.congr_fun hcomp (x k)
  exact ⟨ι₀, y, hcomp, hroots_qp, hy_rad, hsmooth_qp,
    hpt_L ▸ hsmooth_qp.map (algebraMap ℚ_[p] L)⟩

/-- **General $p$-adic Hensel producer for quadratic local total splitting**: $X^2 - C(d)$ is
locally totally split in $\{z \in \mathbb{Q}_p : \|z\| = 1\}$ from a unit approximate root $a_0$. -/
theorem quadratic_totallySplit_padic_producer (d : ℚ) (hd_int : ‖(d : ℚ_[p])‖ ≤ 1) (a₀ : ℤ_[p])
    (ha₀_approx : ‖(a₀ : ℚ_[p]) ^ 2 - (d : ℚ_[p])‖ < 1) (ha₀_deriv : ‖(2 : ℤ_[p]) * a₀‖ = 1) :
    IsLocallyTotallySplitIn (Polynomial.X ^ 2 - Polynomial.C d) ℚ_[p] {z : ℚ_[p] | ‖z‖ = 1} := by
  let d_int : ℤ_[p] := Padic.lift (d : ℚ_[p]) hd_int
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C d_int
  have ha₀_unit : ‖a₀‖ = 1 := by
    have hmul : ‖(2 : ℤ_[p])‖ * ‖a₀‖ = 1 := by simpa [norm_mul] using ha₀_deriv
    nlinarith [PadicInt.norm_le_one (2 : ℤ_[p]), PadicInt.norm_le_one a₀,
      norm_nonneg (2 : ℤ_[p]), norm_nonneg a₀]
  have hF_aeval : ‖F.aeval a₀‖ < 1 := by
    have hev : (F.aeval a₀ : ℚ_[p]) = (a₀ : ℚ_[p]) ^ 2 - (d : ℚ_[p]) := by simp [F, d_int]
    rwa [← PadicInt.norm_coe, hev]
  have hF_deriv : ‖F.derivative.aeval a₀‖ = 1 := by
    have hder : F.derivative.aeval a₀ = (2 : ℤ_[p]) * a₀ := by
      simp only [F, Polynomial.coe_aeval_eq_eval, Polynomial.derivative_sub,
        Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rwa [hder]
  have hhensel : ‖F.aeval a₀‖ < ‖F.derivative.aeval a₀‖ ^ 2 := by rwa [hF_deriv, one_pow]
  rcases hensels_lemma hhensel with ⟨r, hr0, hr_lt, _, _⟩
  have hr_sq : (r : ℚ_[p]) ^ 2 = (d : ℚ_[p]) := by
    have hr_int : r ^ 2 - d_int = 0 := by simpa [F] using hr0
    simpa [d_int, sub_eq_zero] using congrArg (algebraMap ℤ_[p] ℚ_[p]) hr_int
  have hr_norm : ‖(r : ℚ_[p])‖ = 1 := by
    rw [hF_deriv, ← ha₀_unit] at hr_lt
    rw [PadicInt.norm_coe]
    exact (padicInt_norm_eq_of_sub_lt hr_lt).trans ha₀_unit
  have hd_ne_zero : d ≠ 0 := by
    intro hd0
    subst hd0
    have hr_ne : (r : ℚ_[p]) ≠ 0 := fun h0 => by simp [h0] at hr_norm
    exact pow_ne_zero 2 hr_ne (by simpa using hr_sq)
  have hsep : (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℚ).Separable := by
    refine (Polynomial.isCoprime_iff_aeval_ne_zero _ _).mpr fun {A} _ _ _ x => ?_
    by_cases hx0 : x = 0
    · left
      subst hx0
      simp [hd_ne_zero]
    · right
      have hder : Polynomial.aeval x
          (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℚ)) =
            algebraMap ℚ A 2 * x := by
        rw [sq, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
          Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, one_mul, map_add,
          Polynomial.aeval_X, map_ofNat]
        ring
      rw [hder]
      exact mul_ne_zero (((IsUnit.mk0 (2 : ℚ) (by norm_num)).map (algebraMap ℚ A)).ne_zero) hx0
  have hmap_fact : (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℚ).map (algebraMap ℚ ℚ_[p]) =
      (Polynomial.X - Polynomial.C (r : ℚ_[p])) * (Polynomial.X + Polynomial.C (r : ℚ_[p])) := by
    have hmap : (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℚ).map (algebraMap ℚ ℚ_[p]) =
        Polynomial.X ^ 2 - Polynomial.C (d : ℚ_[p]) := by simp
    rw [hmap, ← hr_sq, map_pow]
    ring
  refine ⟨Polynomial.monic_X_pow_sub_C d two_ne_zero, hsep, ?_, ?_⟩
  · rw [hmap_fact]
    exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C _) (Polynomial.Splits.X_add_C _)
  · intro x hx
    rw [Polynomial.IsRoot.def, hmap_fact, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hx
    change ‖x‖ = 1
    rcases hx with hx1 | hx2
    · rwa [sub_eq_zero.mp hx1]
    · rw [eq_neg_of_add_eq_zero_left hx2, norm_neg]
      exact hr_norm

end PadicHenselLifting

/-! ### 4. Concrete $5$-adic Smooth Witnesses and Singular $3$-adic Sharpness Counterexample -/

/-- The affine unit circle polynomial $x_0^2 + x_1^2 - 1 \in R[x_0, x_1]$. -/
noncomputable def unitCirclePoly (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1

/-- The Weierstrass elliptic curve polynomial $x_1^2 - (x_0^3 - x_0 + 1) \in R[x_0, x_1]$. -/
noncomputable def weierstrassCurvePoly (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 + 1)

/-- The singular affine quadratic cone polynomial $x_0^2 - 3 x_1^2 \in R[x_0, x_1]$. -/
noncomputable def singularConePoly (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.C 3 * MvPolynomial.X 1 ^ 2

private theorem update_pair_snd {α : Type*} (x y z : α) :
    Function.update (![x, y] : Fin 2 → α) 1 z = ![x, z] := by
  ext k
  fin_cases k
  · rfl
  · rfl

section PadicFiveWitnesses

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- First concrete producer for `IsLocallyTotallySplitIn`: $X^2 + 1$ over $\mathbb{Q}_5$. -/
theorem isLocallyTotallySplitIn_X_sq_add_one_padic5 :
    IsLocallyTotallySplitIn (Polynomial.X ^ 2 + 1 : Polynomial ℚ) ℚ_[5] {z : ℚ_[5] | ‖z‖ = 1} := by
  have heq : (Polynomial.X ^ 2 + 1 : Polynomial ℚ) = Polynomial.X ^ 2 - Polynomial.C (-1 : ℚ) := by
    simp [sub_neg_eq_add]
  rw [heq]
  refine quadratic_totallySplit_padic_producer (-1 : ℚ) (by simp) (2 : ℤ_[5]) ?_ ?_
  · have hc2 : ((2 : ℤ_[5]) : ℚ_[5]) = 2 := rfl
    have h5 : ((2 : ℤ_[5]) : ℚ_[5]) ^ 2 - ((-1 : ℚ) : ℚ_[5]) = ((5 : ℤ) : ℚ_[5]) := by
      rw [hc2]
      norm_num
    rw [h5, Padic.norm_intCast_lt_one_iff]
    exact dvd_refl 5
  · have h4 : (2 : ℤ_[5]) * 2 = ((4 : ℤ) : ℤ_[5]) := by norm_num
    rw [h4, PadicInt.norm_intCast_eq_one_iff]
    decide

/-- Second concrete producer for `IsLocallyTotallySplitIn`: $X^2 - 6$ over $\mathbb{Q}_5$. -/
theorem isLocallyTotallySplitIn_X_sq_sub_six_padic5 :
    IsLocallyTotallySplitIn (Polynomial.X ^ 2 - Polynomial.C (6 : ℚ)) ℚ_[5]
      {z : ℚ_[5] | ‖z‖ = 1} := by
  refine quadratic_totallySplit_padic_producer (6 : ℚ) (by simpa using Padic.norm_int_le_one 6)
    (1 : ℤ_[5]) ?_ ?_
  · have h5 : ((1 : ℤ_[5]) : ℚ_[5]) ^ 2 - ((6 : ℚ) : ℚ_[5]) = ((-5 : ℤ) : ℚ_[5]) := by
      simp only [PadicInt.coe_one, Rat.cast_ofNat, Int.cast_neg, Int.cast_ofNat]
      norm_num
    rw [h5, Padic.norm_intCast_lt_one_iff]
    norm_num
  · have h2 : (2 : ℤ_[5]) * 1 = ((2 : ℤ) : ℤ_[5]) := by norm_num
    rw [h2, PadicInt.norm_intCast_eq_one_iff]
    decide

/-- Smooth point $(3/5, 4/5) \in \mathbb{Q}_5^2$ on the unit circle $x_0^2 + x_1^2 - 1 = 0$. -/
theorem isSmoothHypersurfacePoint_unitCircle_padic5_three_four_fifths :
    IsSmoothHypersurfacePoint (unitCirclePoly ℚ_[5]) ![3 / 5, 4 / 5] 1 := by
  refine ⟨?_, ?_⟩
  · simp only [unitCirclePoly, map_sub, map_add, map_pow, map_one, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · have hder : MvPolynomial.pderiv (1 : Fin 2) (unitCirclePoly ℚ_[5]) = 2 * MvPolynomial.X 1 := by
      simp [unitCirclePoly]
    rw [hder]
    simp only [map_mul, map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_one]
    exact IsUnit.mk0 _ (by norm_num)

/-- Integral smooth point $(0, -1) \in \mathbb{Z}_5^2$ on the $5$-adic unit circle along $j = 1$. -/
theorem isSmoothHypersurfacePoint_unitCircle_padicInt5_zero_neg_one :
    IsSmoothHypersurfacePoint (unitCirclePoly ℤ_[5]) ![0, -1] 1 := by
  rw [isSmoothHypersurfacePoint_padicInt_iff]
  refine ⟨by simp [unitCirclePoly], ?_⟩
  have hder : MvPolynomial.pderiv (1 : Fin 2) (unitCirclePoly ℤ_[5]) = 2 * MvPolynomial.X 1 := by
    simp [unitCirclePoly]
  rw [hder]
  have hev : MvPolynomial.eval (![0, -1] : Fin 2 → ℤ_[5]) (2 * MvPolynomial.X 1) =
      ((-2 : ℤ) : ℤ_[5]) := by simp
  rw [hev, PadicInt.norm_intCast_eq_one_iff]
  decide

/-- Every $5 t \in \mathbb{Z}_5$ lifts near $(0, 4) \equiv (0, -1) \pmod 5$ to a smooth
$\mathbb{Z}_5$-point $(5 t, y)$ on $x_0^2 + x_1^2 - 1 = 0$. -/
theorem unitCircle_padicInt5_hensel_lift_mod_five (t : ℤ_[5]) :
    ∃ y : ℤ_[5], IsSmoothHypersurfacePoint (unitCirclePoly ℤ_[5]) ![5 * t, y] 1 ∧
      ‖y - (-1 : ℤ_[5])‖ < 1 := by
  have hsmooth := (isSmoothHypersurfacePoint_padicInt_iff _ _ _).mp
    isSmoothHypersurfacePoint_unitCircle_padicInt5_zero_neg_one
  have hb : ∀ k : Fin 2, k ≠ 1 →
      ‖(![5 * t, -1] : Fin 2 → ℤ_[5]) k - (![0, -1] : Fin 2 → ℤ_[5]) k‖ < 1 := by
    intro k hk
    fin_cases k
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, sub_zero, norm_mul]
      have h5 : ‖(5 : ℤ_[5])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd 5).mpr (dvd_refl 5)
      exact (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one t) (norm_nonneg _)).trans_lt
        (by simpa using h5)
    · exact absurd rfl hk
  rcases implicit_hensel_hypersurface_open_ball (unitCirclePoly ℤ_[5]) ![0, -1] 1
    hsmooth.1 hsmooth.2 ![5 * t, -1] hb with ⟨y, _, hy_lt, _, hy_sm, _⟩
  rw [update_pair_snd] at hy_sm
  exact ⟨y, hy_sm, hy_lt⟩

/-- Hensel lifting of $(3, 4) \pmod 5$ in $\mathbb{Z}_5^2$ on $x_0^2 + x_1^2 = 0$. -/
theorem isotropicConic_padicInt5_three_four_lift :
    ∃ y : ℤ_[5], IsSmoothHypersurfacePoint (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ![3, y] 1 ∧
      ‖y - 4‖ < 1 := by
  let g : MvPolynomial (Fin 2) ℤ_[5] := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  let F : Polynomial ℤ_[5] := coordSlice g ![3, 4] 1
  have hF_aeval : ‖F.aeval (4 : ℤ_[5])‖ < 1 := by
    rw [aeval_coordSlice, update_pair_snd]
    have hev : MvPolynomial.eval (![3, 4] : Fin 2 → ℤ_[5]) g = ((25 : ℤ) : ℤ_[5]) := by
      simp only [g, map_add, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    rw [hev, PadicInt.norm_int_lt_one_iff_dvd]
    norm_num
  have hF_deriv : ‖F.derivative.aeval (4 : ℤ_[5])‖ = 1 := by
    rw [Polynomial.coe_aeval_eq_eval, eval_derivative_coordSlice, update_pair_snd]
    have hder : MvPolynomial.pderiv (1 : Fin 2) g = 2 * MvPolynomial.X 1 := by simp [g]
    rw [hder]
    have hev : MvPolynomial.eval (![3, 4] : Fin 2 → ℤ_[5]) (2 * MvPolynomial.X 1) =
        ((8 : ℤ) : ℤ_[5]) := by
      simp only [map_mul, map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_one]
      norm_num
    rw [hev, PadicInt.norm_intCast_eq_one_iff]
    decide
  have hhensel : ‖F.aeval (4 : ℤ_[5])‖ < ‖F.derivative.aeval (4 : ℤ_[5])‖ ^ 2 := by
    rwa [hF_deriv, one_pow]
  rcases hensels_lemma hhensel with ⟨y, hy0, hy_lt, hy_der_eq, _⟩
  refine ⟨y, (isSmoothHypersurfacePoint_padicInt_iff _ _ _).mpr ⟨?_, ?_⟩,
    by rwa [hF_deriv] at hy_lt⟩
  · rw [← update_pair_snd 3 4 y, ← aeval_coordSlice]
    exact hy0
  · rw [← update_pair_snd 3 4 y, ← eval_derivative_coordSlice, ← Polynomial.coe_aeval_eq_eval,
      hy_der_eq, hF_deriv]

/-- Smooth point $(1, 1) \in \mathbb{Z}_5^2$ on $x_1^2 - (x_0^3 - x_0 + 1) = 0$ along $j = 1$. -/
theorem isSmoothHypersurfacePoint_weierstrass_padicInt5_one_one_snd :
    IsSmoothHypersurfacePoint (weierstrassCurvePoly ℤ_[5]) ![1, 1] 1 := by
  rw [isSmoothHypersurfacePoint_padicInt_iff]
  refine ⟨by simp [weierstrassCurvePoly], ?_⟩
  have hder : MvPolynomial.pderiv (1 : Fin 2) (weierstrassCurvePoly ℤ_[5]) =
      2 * MvPolynomial.X 1 := by simp [weierstrassCurvePoly]
  rw [hder]
  have hev : MvPolynomial.eval (![1, 1] : Fin 2 → ℤ_[5]) (2 * MvPolynomial.X 1) =
      ((2 : ℤ) : ℤ_[5]) := by simp
  rw [hev, PadicInt.norm_intCast_eq_one_iff]
  decide

/-- Smooth point $(1, 1) \in \mathbb{Z}_5^2$ on $x_1^2 - (x_0^3 - x_0 + 1) = 0$ along $j = 0$. -/
theorem isSmoothHypersurfacePoint_weierstrass_padicInt5_one_one_fst :
    IsSmoothHypersurfacePoint (weierstrassCurvePoly ℤ_[5]) ![1, 1] 0 := by
  rw [isSmoothHypersurfacePoint_padicInt_iff]
  refine ⟨by simp [weierstrassCurvePoly], ?_⟩
  have hder : MvPolynomial.pderiv (0 : Fin 2) (weierstrassCurvePoly ℤ_[5]) =
      -(3 * MvPolynomial.X 0 ^ 2 - 1) := by simp [weierstrassCurvePoly]
  rw [hder]
  have hev : MvPolynomial.eval (![1, 1] : Fin 2 → ℤ_[5]) (-(3 * MvPolynomial.X 0 ^ 2 - 1)) =
      ((-2 : ℤ) : ℤ_[5]) := by
    simp only [map_neg, map_sub, map_mul, map_ofNat, map_pow, map_one, MvPolynomial.eval_X,
      Matrix.cons_val_zero]
    norm_num
  rw [hev, PadicInt.norm_intCast_eq_one_iff]
  decide

/-- Smooth point $(1, 1) \in \mathbb{Q}_5^2$ on $x_1^2 - (x_0^3 - x_0 + 1) = 0$. -/
theorem isSmoothHypersurfacePoint_weierstrass_padic5_one_one :
    IsSmoothHypersurfacePoint (weierstrassCurvePoly ℚ_[5]) ![1, 1] 1 := by
  have hmap := isSmoothHypersurfacePoint_weierstrass_padicInt5_one_one_snd.map
    (algebraMap ℤ_[5] ℚ_[5])
  have hpoly : MvPolynomial.map (algebraMap ℤ_[5] ℚ_[5]) (weierstrassCurvePoly ℤ_[5]) =
      weierstrassCurvePoly ℚ_[5] := by simp [weierstrassCurvePoly]
  have hpt : ((algebraMap ℤ_[5] ℚ_[5]) ∘ (![1, 1] : Fin 2 → ℤ_[5])) =
      (![1, 1] : Fin 2 → ℚ_[5]) := by
    ext k
    fin_cases k
    · rfl
    · rfl
  rwa [hpoly, hpt] at hmap

/-- Quantitative Hensel neighborhood around $(1, 1)$ on $x_1^2 - (x_0^3 - x_0 + 1) = 0$. -/
theorem weierstrass_padicInt5_hensel_neighborhood {r : ℕ} (hr : 1 ≤ r)
    (x₀ : ℤ_[5]) (hx₀ : ‖x₀ - 1‖ < (5 : ℝ) ^ (-(r : ℤ))) :
    ∃ y : ℤ_[5], IsSmoothHypersurfacePoint (weierstrassCurvePoly ℤ_[5]) ![x₀, y] 1 ∧
      ‖y - 1‖ < (5 : ℝ) ^ (-(r : ℤ)) ∧
      ∀ y' : ℤ_[5], MvPolynomial.eval ![x₀, y'] (weierstrassCurvePoly ℤ_[5]) = 0 →
        ‖y' - 1‖ < 1 → y' = y := by
  have hsm := (isSmoothHypersurfacePoint_padicInt_iff _ _ _).mp
    isSmoothHypersurfacePoint_weierstrass_padicInt5_one_one_snd
  have hb : ∀ k : Fin 2, k ≠ 1 →
      ‖(![x₀, 1] : Fin 2 → ℤ_[5]) k - (![1, 1] : Fin 2 → ℤ_[5]) k‖ < (5 : ℝ) ^ (-(r : ℤ)) := by
    intro k hk
    fin_cases k
    · simpa using hx₀
    · exact absurd rfl hk
  rcases implicit_hensel_hypersurface_neighborhood (weierstrassCurvePoly ℤ_[5]) ![1, 1] 1
    hsm.1 hsm.2 hr ![x₀, 1] hb with ⟨y, _, _, _, hy_rad, hy_sm, hy_uniq⟩
  rw [update_pair_snd] at hy_sm
  refine ⟨y, hy_sm, hy_rad, fun y' hy' hlt' => hy_uniq y' ?_ hlt'⟩
  rwa [update_pair_snd]

end PadicFiveWitnesses

section SingularConeSharpness

/-- The origin $(0, 0)$ lies on the singular cone $x_0^2 - 3 x_1^2 = 0$. -/
theorem singularConePoly_eval_origin (R : Type*) [CommRing R] :
    MvPolynomial.eval ![0, 0] (singularConePoly R) = 0 := by simp [singularConePoly]

/-- Both partial derivatives of $g(x_0, x_1) = x_0^2 - 3 x_1^2$ vanish at $(0, 0)$. -/
theorem singularConePoly_pderiv_origin_eq_zero (R : Type*) [CommRing R] (j : Fin 2) :
    MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv j (singularConePoly R)) = 0 := by
  fin_cases j
  · simp [singularConePoly]
  · simp [singularConePoly]

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The origin $(0, 0) \in \mathbb{Z}_3^2$ is singular along both coordinates. -/
theorem not_isSmoothHypersurfacePoint_singularCone_padicInt3_origin (j : Fin 2) :
    ¬ IsSmoothHypersurfacePoint (singularConePoly ℤ_[3]) ![0, 0] j := fun h => by
  have hunit := h.isUnit_eval_pderiv
  rw [singularConePoly_pderiv_origin_eq_zero] at hunit
  exact not_isUnit_zero hunit

/-- The origin $(0, 0) \in \mathbb{Q}_3^2$ is singular along both coordinates. -/
theorem not_isSmoothHypersurfacePoint_singularCone_padic3_origin (j : Fin 2) :
    ¬ IsSmoothHypersurfacePoint (singularConePoly ℚ_[3]) ![0, 0] j := fun h => by
  have hunit := h.isUnit_eval_pderiv
  rw [singularConePoly_pderiv_origin_eq_zero] at hunit
  exact not_isUnit_zero hunit

/-- **Valuation obstruction on the singular $3$-adic cone**: $x_0^2 - 3 x_1^2 \ne 0$ in
$\mathbb{Q}_3$ for every $x_1 \ne 0$. -/
theorem singularCone_padic3_eval_ne_zero_of_snd_ne_zero {x₀ x₁ : ℚ_[3]} (hx₁ : x₁ ≠ 0) :
    MvPolynomial.eval ![x₀, x₁] (singularConePoly ℚ_[3]) ≠ 0 := by
  intro heval
  have heq : x₀ ^ 2 = (3 : ℚ_[3]) * x₁ ^ 2 :=
    sub_eq_zero.mp (by simpa [singularConePoly] using heval)
  have hval := congrArg Padic.valuation heq
  rw [Padic.valuation_pow, Padic.valuation_mul (by norm_num) (pow_ne_zero 2 hx₁),
    Padic.valuation_pow] at hval
  have hv3 : Padic.valuation (3 : ℚ_[3]) = 1 := by simp
  rw [hv3] at hval
  omega

/-- **Sharpness counterexample**: for every $k \in \mathbb{N}$, $\|3^k - 0\|_3 = 3^{-k}$, yet no
$x_0 \in \mathbb{Q}_3$ satisfies $g(x_0, 3^k) = 0$. -/
theorem singularCone_padic3_no_lift_pow_three (k : ℕ) :
    ‖((3 : ℚ_[3]) ^ k) - 0‖ = (3 : ℝ) ^ (-(k : ℤ)) ∧
      ¬ ∃ x₀ : ℚ_[3], MvPolynomial.eval ![x₀, (3 : ℚ_[3]) ^ k] (singularConePoly ℚ_[3]) = 0 := by
  refine ⟨by simpa using (Padic.norm_p_pow (p := 3) k), fun ⟨x₀, hx₀⟩ => ?_⟩
  exact singularCone_padic3_eval_ne_zero_of_snd_ne_zero (pow_ne_zero k (by norm_num)) hx₀

/-- Integral $\mathbb{Z}_3$ sharpness counterpart for $x_1 = 3^k \in \mathbb{Z}_3$. -/
theorem singularCone_padicInt3_no_lift_pow_three (k : ℕ) :
    ‖((3 : ℤ_[3]) ^ k) - 0‖ = (3 : ℝ) ^ (-(k : ℤ)) ∧
      ¬ ∃ x₀ : ℤ_[3], MvPolynomial.eval ![x₀, (3 : ℤ_[3]) ^ k] (singularConePoly ℤ_[3]) = 0 := by
  refine ⟨by simpa using (PadicInt.norm_p_pow (p := 3) k), fun ⟨x₀, hx₀⟩ => ?_⟩
  have hc3 : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := rfl
  have hcoe : (((MvPolynomial.eval ![x₀, (3 : ℤ_[3]) ^ k]
      (singularConePoly ℤ_[3])) : ℤ_[3]) : ℚ_[3]) = 0 := by rw [hx₀, PadicInt.coe_zero]
  have hev_q : MvPolynomial.eval ![(x₀ : ℚ_[3]), (3 : ℚ_[3]) ^ k] (singularConePoly ℚ_[3]) = 0 := by
    simpa [singularConePoly, hc3] using hcoe
  exact (singularCone_padic3_no_lift_pow_three k).2 ⟨(x₀ : ℚ_[3]), hev_q⟩

end SingularConeSharpness

end NumberTheory.GaloisRepresentations.LocalSplitting
