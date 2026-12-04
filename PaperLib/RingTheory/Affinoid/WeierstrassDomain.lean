module

public import TauCeti.RingTheory.Affinoid.Subdomain.Laurent
public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basis

import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import TauCeti.RingTheory.Affinoid.QuotientNorm
import TauCeti.RingTheory.Affinoid.Restricted.PointNorm
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.Huber.ClosedSubmodule
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.MaximumModulus
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Polynomial

/-!
# Weierstrass Domains, Dense Restriction, the Laurent–Rational Hierarchy, and Subdomain Transitivity

Let $K$ be a nontrivially normed ultrametric field and $A$ a commutative $K$-algebra. This module
develops Weierstrass domains $W(f) = \{x \in \mathrm{Sp}(A) \mid \forall i,\; |f_i(x)| \le 1\}$,
Weierstrass fraction algebras $A\langle f \rangle = A\langle X_1, \dots, X_r \rangle / (X_i - f_i)$,
canonical comparisons with rational and Laurent fraction algebras, topological density of
$A \to A\langle f \rangle$, the inclusion hierarchy $\mathrm{Weierstrass} \subseteq
\mathrm{Laurent} \subseteq \mathrm{Rational}$ with strict separation on the unit circle of
$K\langle X_0 \rangle$, and the Bosch–Güntzer–Remmert perturbation and transitivity theorems for
Weierstrass and rational domains.

## Main declarations

- `TauCeti.weierstrassDomain`, `TauCeti.IsWeierstrassDomain`: Weierstrass subsets of
  $\mathrm{Sp}(A)$ and the predicate of being a Weierstrass domain, closed under finite
  intersections and pullbacks.
- `TauCeti.weierstrassIdeal`, `TauCeti.WeierstrassFraction`, `TauCeti.WeierstrassFraction.lift`:
  the Weierstrass ideal, the Weierstrass fraction algebra $A\langle f \rangle$, and its universal
  extension property.
- `TauCeti.WeierstrassFraction.rationalOneContinuousAlgEquiv`,
  `TauCeti.WeierstrassFraction.laurentEmptyContinuousAlgEquiv`: canonical topological $A$-algebra
  isomorphisms $A\langle f \rangle \simeq A\langle f / 1 \rangle$ and
  $A\langle f \rangle \simeq A\langle f, \emptyset^{-1} \rangle$.
- `TauCeti.WeierstrassFraction.isAffinoidSubdomainMap`,
  `TauCeti.IsWeierstrassDomain.exists_isAffinoidSubdomainMap`: Weierstrass fraction algebras
  represent Weierstrass domains as affinoid subdomains.
- `TauCeti.WeierstrassFraction.denseRange_algebraMap`,
  `TauCeti.WeierstrassFraction.isClosed_ideal_map_algebraMap`,
  `TauCeti.WeierstrassFraction.coe_ideal_map_algebraMap_eq_closure`: dense range of
  $A \to A\langle f \rangle$, closedness of extended ideals, and identification with closures.
- `TauCeti.IsWeierstrassDomain.isRationalDomain`, `TauCeti.IsRationalDomain.of_laurentDomain`,
  `TauCeti.not_denseRange_algebraMap_laurentFraction_unitCircle`,
  `TauCeti.not_isWeierstrassDomain_laurentDomain_unitCircle`: the inclusion hierarchy and
  unit-circle separation on $K\langle X_0 \rangle$.
- `TauCeti.weierstrassDomain_subset_of_forall_pointNorm_sub_le_one`,
  `TauCeti.weierstrassDomain_eq_of_supSeminorm_sub_le_one`,
  `TauCeti.span_eq_top_and_rationalDomain_eq_of_forall_pointNorm_sub_lt`,
  `TauCeti.IsWeierstrassDomain.image`, `TauCeti.IsRationalDomain.image`: perturbation stability and
  transitivity of Weierstrass and rational domains.
-/

public section

namespace TauCeti

open _root_.MvPowerSeries TauCeti.MvPowerSeries TauCeti.Huber

universe u

section WeierstrassDomain

variable {K : Type*} [NontriviallyNormedField K] {A : Type*} [CommRing A] [Algebra K A] {r r' : ℕ}

variable (K) in
/-- **The Weierstrass domain** $W(f) = \{x \in \mathrm{Sp}(A) \mid \forall i,\; |f_i(x)| \le 1\}$
cut out in $\mathrm{Sp}(A)$ by $f : \mathrm{Fin}\, r \to A$. -/
def weierstrassDomain (f : Fin r → A) : Set (MaximalSpectrum A) :=
  {x | ∀ i, pointNorm K x (f i) ≤ 1}

/-- Explicit set-comprehension characterization of `TauCeti.weierstrassDomain`. -/
theorem weierstrassDomain_def (f : Fin r → A) :
    weierstrassDomain K f = {x | ∀ i, pointNorm K x (f i) ≤ 1} := (rfl)

/-- Membership characterization for `TauCeti.weierstrassDomain`. -/
@[simp, grind =]
theorem mem_weierstrassDomain {f : Fin r → A} {x : MaximalSpectrum A} :
    x ∈ weierstrassDomain K f ↔ ∀ i, pointNorm K x (f i) ≤ 1 := Iff.rfl

/-- Every Weierstrass domain $W(f)$ equals the Laurent domain $L(f, \emptyset^{-1})$. -/
theorem weierstrassDomain_eq_laurentDomain_elim0 (f : Fin r → A) :
    weierstrassDomain K f = laurentDomain K f (Fin.elim0 : Fin 0 → A) := by ext x; simp

/-- Every Weierstrass domain $W(f)$ equals the unit-denominator rational domain $R(f / 1)$. -/
theorem weierstrassDomain_eq_rationalDomain_one (f : Fin r → A) :
    weierstrassDomain K f = rationalDomain K (1 : A) f := by ext x; simp

/-- The Weierstrass domain cut out by the empty tuple `Fin.elim0` is `Set.univ`. -/
@[simp]
theorem weierstrassDomain_elim0 :
    weierstrassDomain K (Fin.elim0 : Fin 0 → A) = Set.univ := by ext x; simp

/-- Concatenating defining tuples intersects the corresponding Weierstrass domains. -/
@[simp]
theorem weierstrassDomain_append (f : Fin r → A) (f' : Fin r' → A) :
    weierstrassDomain K (Fin.append f f') = weierstrassDomain K f ∩ weierstrassDomain K f' := by
  ext x; simp only [mem_weierstrassDomain, Set.mem_inter_iff, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right]

variable (K) in
/-- **Weierstrass domains.** A subset $U \subseteq \mathrm{Sp}(A)$ is a Weierstrass domain if
$U = W(f)$ for some $r \in \mathbb{N}$ and $f : \mathrm{Fin}\, r \to A$. -/
def IsWeierstrassDomain (U : Set (MaximalSpectrum A)) : Prop :=
  ∃ (r : ℕ) (f : Fin r → A), U = weierstrassDomain K f

/-- Explicit existential characterization of `TauCeti.IsWeierstrassDomain`. -/
theorem isWeierstrassDomain_def (U : Set (MaximalSpectrum A)) :
    IsWeierstrassDomain K U = ∃ (r : ℕ) (f : Fin r → A), U = weierstrassDomain K f := (rfl)

/-- Predicate equivalence characterizing `TauCeti.IsWeierstrassDomain`. -/
@[simp, grind =]
theorem isWeierstrassDomain_iff {U : Set (MaximalSpectrum A)} :
    IsWeierstrassDomain K U ↔ ∃ (r : ℕ) (f : Fin r → A), U = weierstrassDomain K f := Iff.rfl

/-- Every set of the form `weierstrassDomain K f` satisfies `IsWeierstrassDomain K`. -/
theorem isWeierstrassDomain_weierstrassDomain (f : Fin r → A) :
    IsWeierstrassDomain K (weierstrassDomain K f) := ⟨r, f, rfl⟩

namespace IsWeierstrassDomain

/-- The whole maximal spectrum $\mathrm{Sp}(A) = W(\emptyset)$ is a Weierstrass domain. -/
theorem univ : IsWeierstrassDomain K (Set.univ : Set (MaximalSpectrum A)) :=
  ⟨0, Fin.elim0, weierstrassDomain_elim0.symm⟩

/-- The empty subset $\emptyset \subseteq \mathrm{Sp}(A)$ is a Weierstrass domain. -/
theorem empty : IsWeierstrassDomain K (∅ : Set (MaximalSpectrum A)) := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  exact ⟨1, fun _ ↦ algebraMap K A c, by
    rw [weierstrassDomain_eq_rationalDomain_one, rationalDomain_one_algebraMap_eq_empty hc]⟩

/-- The binary intersection of two Weierstrass domains is a Weierstrass domain. -/
theorem inter {U V : Set (MaximalSpectrum A)} (hU : IsWeierstrassDomain K U)
    (hV : IsWeierstrassDomain K V) : IsWeierstrassDomain K (U ∩ V) := by
  obtain ⟨r, f, rfl⟩ := hU; obtain ⟨s, g, rfl⟩ := hV
  exact ⟨r + s, Fin.append f g, (weierstrassDomain_append f g).symm⟩

/-- Any finite indexed intersection of Weierstrass domains is a Weierstrass domain. -/
theorem iInter {ι : Type*} [Finite ι] {U : ι → Set (MaximalSpectrum A)}
    (hU : ∀ i, IsWeierstrassDomain K (U i)) : IsWeierstrassDomain K (⋂ i, U i) := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, IsWeierstrassDomain K (⋂ i ∈ s, U i) by simpa using this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using univ
  | insert i s _ ih => simpa [Finset.set_biInter_insert] using (hU i).inter ih

/-- Every Weierstrass domain is a rational domain via unit denominator $1 \in A$. -/
theorem isRationalDomain {U : Set (MaximalSpectrum A)} (hU : IsWeierstrassDomain K U) :
    IsRationalDomain K U := by
  obtain ⟨r, f, rfl⟩ := hU; rw [weierstrassDomain_eq_rationalDomain_one]
  exact isRationalDomain_rationalDomain
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) isUnit_one)

end IsWeierstrassDomain

end WeierstrassDomain

section WeierstrassPreimage

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] {r : ℕ}

namespace IsAffinoidAlgebra

/-- The preimage of a Weierstrass domain `W(f)` along `hB.maximalSpectrumComap φ` is `W(φ ∘ f)`.
-/
@[simp]
theorem preimage_maximalSpectrumComap_weierstrassDomain (hB : IsAffinoidAlgebra K B)
    (φ : A →ₐ[K] B) (f : Fin r → A) :
    hB.maximalSpectrumComap φ ⁻¹' weierstrassDomain K f = weierstrassDomain K (φ ∘ f) := by
  ext y; simp

/-- For $\varphi : A \to B$ into a completely normed affinoid $K$-algebra, $\mathrm{Sp}(B) \to
\mathrm{Sp}(A)$ lands in $W(f)$ if and only if every $\varphi(f_i)$ is power-bounded. -/
theorem range_maximalSpectrumComap_subset_weierstrassDomain_iff
    {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) {f : Fin r → A} :
    Set.range (hB.maximalSpectrumComap φ) ⊆ weierstrassDomain K f ↔
      ∀ i, IsPowerBounded (φ (f i)) := by
  simp_rw [hB.isPowerBounded_iff_forall_pointNorm_le_one, Set.range_subset_iff,
    mem_weierstrassDomain, pointNorm_maximalSpectrumComap]
  exact ⟨fun h i y ↦ h y i, fun h y i ↦ h i y⟩

end IsAffinoidAlgebra

namespace IsWeierstrassDomain

/-- The preimage of a Weierstrass domain of $\mathrm{Sp}(A)$ along $\varphi : A \to B$ into an
affinoid $K$-algebra is a Weierstrass domain of $\mathrm{Sp}(B)$. -/
theorem preimage (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B)
    {U : Set (MaximalSpectrum A)} (hU : IsWeierstrassDomain K U) :
    IsWeierstrassDomain K (hB.maximalSpectrumComap φ ⁻¹' U) := by
  obtain ⟨r, f, rfl⟩ := hU; rw [hB.preimage_maximalSpectrumComap_weierstrassDomain]
  exact ⟨r, φ ∘ f, rfl⟩

end IsWeierstrassDomain

end WeierstrassPreimage

section WeierstrassFraction

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A] {r : ℕ}

/-- **The Weierstrass ideal** $\mathfrak{w}(f) \subseteq A\langle X_1, \dots, X_r \rangle$ generated
by $X_i - f_i$ for $i \in \mathrm{Fin}\, r$. -/
noncomputable def weierstrassIdeal (f : Fin r → A) :
    Ideal (IsRestricted.subring (R := A) (fun _ : Fin r ↦ 1)) :=
  Ideal.span (Set.range fun i ↦ ⟨X i, isRestricted_X _ i⟩ - algebraMap A _ (f i))

/-- Explicit span formula for `TauCeti.weierstrassIdeal`. -/
theorem weierstrassIdeal_def (f : Fin r → A) :
    weierstrassIdeal f =
      Ideal.span (Set.range fun i ↦ ⟨X i, isRestricted_X _ i⟩ - algebraMap A _ (f i)) := (rfl)

/-- The Weierstrass ideal $\mathfrak{w}(f)$ equals `rationalIdeal 1 f`. -/
theorem weierstrassIdeal_eq_rationalIdeal_one (f : Fin r → A) :
    weierstrassIdeal f = rationalIdeal (1 : A) f := by
  rw [weierstrassIdeal_def, rationalIdeal_eq_span]; simp

/-- **The Weierstrass fraction algebra** $A\langle f \rangle = A\langle X_1, \dots, X_r \rangle /
(X_i - f_i)$, carrying the quotient ring, algebra, and topology of `Ideal.Quotient`. -/
noncomputable abbrev WeierstrassFraction (f : Fin r → A) :=
  IsRestricted.subring (R := A) (fun _ : Fin r ↦ 1) ⧸ weierstrassIdeal f

namespace WeierstrassFraction

variable {f : Fin r → A}

/-- In `WeierstrassFraction f`, the coset of `X i` equals the image of `f i`. -/
@[simp, grind =]
theorem mk_X (i : Fin r) :
    Ideal.Quotient.mk (weierstrassIdeal f) ⟨X i, isRestricted_X _ i⟩ =
      algebraMap A (WeierstrassFraction f) (f i) := by
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]; exact Ideal.subset_span ⟨i, rfl⟩

/-- The image of each $f_i$ in $A\langle f \rangle$ is power-bounded for the quotient topology. -/
theorem isPowerBounded_algebraMap (i : Fin r) :
    IsPowerBounded (algebraMap A (WeierstrassFraction f) (f i)) :=
  mk_X (f := f) i ▸ (isPowerBounded_X (R := A) i).quotientMk (weierstrassIdeal f)

/-- **Canonical topological $A$-algebra isomorphism** $A\langle f \rangle \simeq A\langle f / 1
\rangle$ with the unit-denominator rational fraction algebra. -/
noncomputable def rationalOneContinuousAlgEquiv (f : Fin r → A) :
    WeierstrassFraction f ≃A[A] RationalFraction (1 : A) f :=
  { Ideal.quotientEquivAlgOfEq A (weierstrassIdeal_eq_rationalIdeal_one f) with
    continuous_toFun := continuous_coinduced_dom.mpr continuous_quot_mk
    continuous_invFun := continuous_coinduced_dom.mpr continuous_quot_mk }

/-- `rationalOneContinuousAlgEquiv f` sends the coset of `p` in `WeierstrassFraction f` to the
coset of `p` in `RationalFraction 1 f`. -/
@[simp]
theorem rationalOneContinuousAlgEquiv_mk (f : Fin r → A)
    (p : IsRestricted.subring (R := A) (fun _ : Fin r ↦ 1)) :
    rationalOneContinuousAlgEquiv f (Ideal.Quotient.mk (weierstrassIdeal f) p) =
      Ideal.Quotient.mk (rationalIdeal (1 : A) f) p := (rfl)

/-- The inverse of `rationalOneContinuousAlgEquiv f` sends the coset of `p` in
`RationalFraction 1 f` to the coset of `p` in `WeierstrassFraction f`. -/
@[simp]
theorem rationalOneContinuousAlgEquiv_symm_mk (f : Fin r → A)
    (p : IsRestricted.subring (R := A) (fun _ : Fin r ↦ 1)) :
    (rationalOneContinuousAlgEquiv f).symm (Ideal.Quotient.mk (rationalIdeal (1 : A) f) p) =
      Ideal.Quotient.mk (weierstrassIdeal f) p := (rfl)

/-- `rationalOneContinuousAlgEquiv f` commutes with the structure maps from `A`. -/
@[simp]
theorem rationalOneContinuousAlgEquiv_algebraMap (f : Fin r → A) (a : A) :
    rationalOneContinuousAlgEquiv f (algebraMap A (WeierstrassFraction f) a) =
      algebraMap A (RationalFraction (1 : A) f) a :=
  (rationalOneContinuousAlgEquiv f).commutes a

/-- The inverse of `rationalOneContinuousAlgEquiv f` commutes with the structure maps from `A`. -/
@[simp]
theorem rationalOneContinuousAlgEquiv_symm_algebraMap (f : Fin r → A) (a : A) :
    (rationalOneContinuousAlgEquiv f).symm (algebraMap A (RationalFraction (1 : A) f) a) =
      algebraMap A (WeierstrassFraction f) a :=
  (rationalOneContinuousAlgEquiv f).symm.commutes a

/-- **Canonical topological $A$-algebra isomorphism** $A\langle f \rangle \simeq A\langle f,
\emptyset^{-1} \rangle$ with the empty-denominator Laurent fraction algebra. -/
noncomputable def laurentEmptyContinuousAlgEquiv (f : Fin r → A) :
    WeierstrassFraction f ≃A[A] LaurentFraction f (Fin.elim0 : Fin 0 → A) := by
  let σ : Fin r ≃ Fin (r + 0) := finCongr (Nat.add_zero r).symm
  let ren : IsRestricted.subring (R := A) (fun _ : Fin r ↦ 1) ≃ₐ[A]
      IsRestricted.subring (R := A) (fun _ : Fin (r + 0) ↦ 1) :=
    IsRestricted.renameAlgEquiv σ (fun _ : Fin (r + 0) ↦ (1 : ℝ))
  have hren_cont : Continuous ren := (AddMonoidHomClass.isometry_of_norm ren
    (IsRestricted.norm_renameAlgEquiv σ (fun _ : Fin (r + 0) ↦ (1 : ℝ)))).continuous
  have hren_symm_cont : Continuous ren.symm := by
    rw [IsRestricted.renameAlgEquiv_symm]
    exact (AddMonoidHomClass.isometry_of_norm _
      (IsRestricted.norm_renameAlgEquivOfEq σ.symm (fun _ : Fin r ↦ (1 : ℝ)) _)).continuous
  have hI : laurentFractionIdeal f (Fin.elim0 : Fin 0 → A) =
      Ideal.map (ren : _ →+* _) (weierstrassIdeal f) := by
    rw [laurentFractionIdeal_def, weierstrassIdeal_def, Ideal.map_span,
      Set.range_eq_empty (f := fun j : Fin 0 ↦ _), Ideal.span_empty, sup_bot_eq, ← Set.range_comp]
    refine congrArg Ideal.span (congrArg Set.range (funext fun i ↦ ?_))
    simp only [Function.comp_apply, map_sub, RingHom.coe_coe, AlgEquiv.commutes]
    congr 1; apply Subtype.ext
    rw [IsRestricted.coe_renameAlgEquiv]; change X (Fin.castAdd 0 i) = rename σ (X i)
    rw [rename_X]; rfl
  exact { Ideal.quotientEquivAlg (weierstrassIdeal f)
      (laurentFractionIdeal f (Fin.elim0 : Fin 0 → A)) ren hI with
    continuous_toFun := continuous_coinduced_dom.mpr (continuous_quot_mk.comp hren_cont)
    continuous_invFun := continuous_coinduced_dom.mpr (continuous_quot_mk.comp hren_symm_cont) }

/-- `laurentEmptyContinuousAlgEquiv f` commutes with the structure maps from `A`. -/
@[simp]
theorem laurentEmptyContinuousAlgEquiv_algebraMap (f : Fin r → A) (a : A) :
    laurentEmptyContinuousAlgEquiv f (algebraMap A (WeierstrassFraction f) a) =
      algebraMap A (LaurentFraction f (Fin.elim0 : Fin 0 → A)) a :=
  (laurentEmptyContinuousAlgEquiv f).commutes a

/-- The inverse of `laurentEmptyContinuousAlgEquiv f` commutes with the structure maps from `A`. -/
@[simp]
theorem laurentEmptyContinuousAlgEquiv_symm_algebraMap (f : Fin r → A) (a : A) :
    (laurentEmptyContinuousAlgEquiv f).symm
        (algebraMap A (LaurentFraction f (Fin.elim0 : Fin 0 → A)) a) =
      algebraMap A (WeierstrassFraction f) a :=
  (laurentEmptyContinuousAlgEquiv f).symm.commutes a

/-- Evaluation of `laurentEmptyContinuousAlgEquiv f` on a quotient class in
`WeierstrassFraction f`. -/
@[simp]
theorem laurentEmptyContinuousAlgEquiv_mk (f : Fin r → A)
    (p : IsRestricted.subring (R := A) (fun _ : Fin r ↦ 1)) :
    laurentEmptyContinuousAlgEquiv f (Ideal.Quotient.mk (weierstrassIdeal f) p) =
      Ideal.Quotient.mk (laurentFractionIdeal f (Fin.elim0 : Fin 0 → A))
        (IsRestricted.renameAlgEquiv (finCongr (Nat.add_zero r).symm)
          (fun _ : Fin (r + 0) ↦ (1 : ℝ)) p) := (rfl)

/-- Evaluation of `(laurentEmptyContinuousAlgEquiv f).symm` on a quotient class in
`LaurentFraction f Fin.elim0`. -/
@[simp]
theorem laurentEmptyContinuousAlgEquiv_symm_mk (f : Fin r → A)
    (p : IsRestricted.subring (R := A) (fun _ : Fin (r + 0) ↦ 1)) :
    (laurentEmptyContinuousAlgEquiv f).symm
        (Ideal.Quotient.mk (laurentFractionIdeal f (Fin.elim0 : Fin 0 → A)) p) =
      Ideal.Quotient.mk (weierstrassIdeal f)
        ((IsRestricted.renameAlgEquiv (finCongr (Nat.add_zero r).symm)
          (fun _ : Fin (r + 0) ↦ (1 : ℝ))).symm p) := (rfl)

/-- **Dense range of the canonical Weierstrass map.** Over any ultrametric normed commutative ring
$A$, the canonical homomorphism $A \to A\langle f \rangle$ has dense range. -/
theorem denseRange_algebraMap (f : Fin r → A) :
    DenseRange (algebraMap A (WeierstrassFraction f)) := by
  refine ((Ideal.Quotient.mk_surjective (I := weierstrassIdeal f)).denseRange.comp
      denseRange_polynomialToRestricted continuous_quot_mk).mono ?_
  rintro _ ⟨p, rfl⟩
  let φ : MvPolynomial (Fin r) A →ₐ[A] WeierstrassFraction f :=
    (Ideal.Quotient.mkₐ A (weierstrassIdeal f)).comp (polynomialToRestricted (fun _ ↦ (1 : ℝ)))
  let ψ : MvPolynomial (Fin r) A →ₐ[A] WeierstrassFraction f :=
    (IsScalarTower.toAlgHom A A (WeierstrassFraction f)).comp (MvPolynomial.aeval f)
  have heq : ψ = φ := MvPolynomial.algHom_ext fun i ↦ by simp [ψ, φ, polynomialToRestricted_X]
  exact ⟨MvPolynomial.aeval f p, DFunLike.congr_fun heq p⟩

/-- Continuous maps from $A\langle f \rangle$ to a Hausdorff space agreeing on $A$ are equal. -/
theorem continuous_ext_algebraMap {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {g₁ g₂ : WeierstrassFraction f → Z} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (heq : ∀ a : A, g₁ (algebraMap A (WeierstrassFraction f) a) =
      g₂ (algebraMap A (WeierstrassFraction f) a)) : g₁ = g₂ :=
  (denseRange_algebraMap f).equalizer hg₁ hg₂ (funext heq)

end WeierstrassFraction

end WeierstrassFraction

namespace WeierstrassFraction

section Affinoid

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A] [CompleteSpace A]
  (hA : IsAffinoidAlgebra K A) {r : ℕ} {f : Fin r → A}

include hA in
/-- **Weierstrass fractions of an affinoid algebra are affinoid.** -/
theorem isAffinoidAlgebra (f : Fin r → A) : IsAffinoidAlgebra K (WeierstrassFraction f) :=
  (hA.isRestricted_subring (τ := Fin r)).quotient (weierstrassIdeal f)

section NormedTarget

variable {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
  [CompleteSpace B] (hB : IsAffinoidAlgebra K B)

/-- **Universal extension of $\varphi : A \to B$ to $A\langle f \rangle$** when each
$\varphi(f_i)$ is power-bounded. -/
noncomputable def lift (φ : A →ₐ[K] B) (hf : ∀ i, IsPowerBounded (φ (f i))) :
    WeierstrassFraction f →ₐ[K] B :=
  Ideal.Quotient.liftₐ (weierstrassIdeal f) (hA.restrictedLift hB φ hf) fun _ hx ↦
    RingHom.mem_ker.mp <| (weierstrassIdeal_def f).trans_le
      (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp)) hx

variable (φ : A →ₐ[K] B) (hf : ∀ i, IsPowerBounded (φ (f i)))

/-- `WeierstrassFraction.lift` restricts along `algebraMap A (WeierstrassFraction f)` to `φ`. -/
@[simp]
theorem lift_algebraMap (a : A) :
    lift hA hB φ hf (algebraMap A (WeierstrassFraction f) a) = φ a := by
  rw [← Ideal.Quotient.mk_algebraMap]
  exact IsAffinoidAlgebra.restrictedLift_algebraMap hA hB φ hf a

/-- `WeierstrassFraction.lift` is continuous for the quotient topology on $A\langle f \rangle$. -/
theorem continuous_lift : Continuous (lift hA hB φ hf) :=
  have := (hA.isRestricted_subring (τ := Fin r)).isNoetherianRing
  Ideal.Quotient.continuous_lift _ (hB.continuous_algHom (hA.restrictedLift hB φ hf)) _

include hA hB in
/-- **$K$-algebra homomorphisms out of $A\langle f \rangle$ are uniquely determined on $A$.** -/
theorem algHom_ext {ψ₁ ψ₂ : WeierstrassFraction f →ₐ[K] B}
    (hC : ∀ a, ψ₁ (algebraMap A _ a) = ψ₂ (algebraMap A _ a)) : ψ₁ = ψ₂ := by
  refine Ideal.Quotient.algHom_ext K (IsAffinoidAlgebra.algHom_ext_isRestricted_subring hA hB
    (fun a ↦ by simpa [← Ideal.Quotient.mk_algebraMap] using hC a) fun i ↦ ?_)
  simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, mk_X] using hC (f i)

include hA hB in
/-- **Universal property of $A\langle f \rangle$** in terms of power-boundedness. -/
theorem existsUnique_algHom (φ : A →ₐ[K] B) :
    (∃! ψ : WeierstrassFraction f →ₐ[K] B, ∀ a, ψ (algebraMap A _ a) = φ a) ↔
      ∀ i, IsPowerBounded (φ (f i)) := by
  refine ⟨fun ⟨ψ, hψ, _⟩ i ↦ ?_, fun hf ↦ ⟨lift hA hB φ hf, lift_algebraMap hA hB φ hf,
    fun ψ hψ ↦ algHom_ext hA hB fun a ↦ by rw [hψ, lift_algebraMap]⟩⟩
  rw [← hψ (f i), ← mk_X]; exact hA.isPowerBounded_map_quotient_X hB ψ i

include hA hB in
/-- **Universal property of $A\langle f \rangle$ in terms of classical points.** -/
theorem existsUnique_algHom_iff_range_subset (φ : A →ₐ[K] B) :
    (∃! ψ : WeierstrassFraction f →ₐ[K] B, ∀ a, ψ (algebraMap A _ a) = φ a) ↔
      Set.range (hB.maximalSpectrumComap φ) ⊆ weierstrassDomain K f := by
  rw [existsUnique_algHom hA hB, hB.range_maximalSpectrumComap_subset_weierstrassDomain_iff]

end NormedTarget

include hA in
/-- Every classical point of $A\langle f \rangle$ contracts to a point of $W(f)$. -/
theorem maximalSpectrumComap_mem_weierstrassDomain (x : MaximalSpectrum (WeierstrassFraction f)) :
    (isAffinoidAlgebra hA f).maximalSpectrumComap (IsScalarTower.toAlgHom K A _) x ∈
      weierstrassDomain K f := fun i ↦ by
  rw [IsAffinoidAlgebra.pointNorm_maximalSpectrumComap, IsScalarTower.coe_toAlgHom', ← mk_X]
  exact hA.pointNorm_quotientMk_X_le_one x i

include hA in
/-- **Weierstrass domains are affinoid subdomains.** The structure map $A \to A\langle f \rangle$
represents $W(f) \subseteq \mathrm{Sp}(A)$ among all affinoid test algebras. -/
theorem isAffinoidSubdomainMap :
    IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A (WeierstrassFraction f))
      (weierstrassDomain K f) where
  isAffinoidAlgebra := isAffinoidAlgebra hA f
  range_maximalSpectrumComap_subset :=
    Set.range_subset_iff.mpr (maximalSpectrumComap_mem_weierstrassDomain hA)
  existsUnique_algHom {C} _ _ hC ψ hψ := by
    let _ := hC.residueNormedCommRing; let _ := hC.residueNormedAlgebra
    have := hC.isUltrametricDist_residueNormedCommRing
    have := hC.completeSpace_residueNormedCommRing
    obtain ⟨χ, hχ, huniq⟩ := (existsUnique_algHom_iff_range_subset hA hC ψ).mpr hψ
    exact ⟨χ, AlgHom.ext hχ, fun θ hθ ↦ huniq θ (AlgHom.congr_fun hθ)⟩

include hA in
/-- Every extended ideal $I \cdot A\langle f \rangle$ is closed in $A\langle f \rangle$. -/
theorem isClosed_ideal_map_algebraMap (f : Fin r → A) (I : Ideal A) :
    IsClosed ((I.map (algebraMap A (WeierstrassFraction f)) : Ideal (WeierstrassFraction f)) :
      Set (WeierstrassFraction f)) := by
  have := (hA.isRestricted_subring (τ := Fin r)).isNoetherianRing
  have := IsTateRing.of_normedAlgebra K (IsRestricted.subring (R := A) (fun _ : Fin r ↦ 1))
  have : IsClosed (weierstrassIdeal f : Set (IsRestricted.subring (R := A) (fun _ : Fin r ↦ 1))) :=
    isClosed_of_isNoetherian (weierstrassIdeal f)
  have : IsNoetherianRing (WeierstrassFraction f) := (isAffinoidAlgebra hA f).isNoetherianRing
  have := IsTateRing.of_normedAlgebra K (WeierstrassFraction f)
  exact (isNoetherianRing_iff_forall_isClosed (A := WeierstrassFraction f)).mp inferInstance _

include hA in
/-- **Extended ideals in Weierstrass localizations equal topological closures.** For every ideal
$I \subseteq A$, $I \cdot A\langle f \rangle = \overline{\mathrm{im}(I)}$. -/
theorem coe_ideal_map_algebraMap_eq_closure (f : Fin r → A) (I : Ideal A) :
    ((I.map (algebraMap A (WeierstrassFraction f)) : Ideal (WeierstrassFraction f)) :
      Set (WeierstrassFraction f)) =
        closure (algebraMap A (WeierstrassFraction f) '' (I : Set A)) := by
  let S := algebraMap A (WeierstrassFraction f) '' (I : Set A)
  have hclosed := isClosed_ideal_map_algebraMap hA f I
  refine le_antisymm ?_ (hclosed.closure_subset_iff.mpr ?_)
  · intro z hz; refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, rfl⟩; exact subset_closure ⟨a, ha, rfl⟩
    · exact subset_closure ⟨0, I.zero_mem, map_zero _⟩
    · intro x y _ _ hx hy
      have hmem : (x, y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
      refine closure_mono ?_ (image_closure_subset_closure_image continuous_add ⟨(x, y), hmem, rfl⟩)
      rintro _ ⟨⟨_, _⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
      exact ⟨a + b, I.add_mem ha hb, map_add _ a b⟩
    · intro b x _ hx
      have hmem : (b, x) ∈ closure (Set.range (algebraMap A (WeierstrassFraction f)) ×ˢ S) := by
        rw [closure_prod_eq]; exact ⟨denseRange_algebraMap f b, hx⟩
      refine closure_mono ?_ (image_closure_subset_closure_image continuous_mul ⟨(b, x), hmem, rfl⟩)
      rintro _ ⟨⟨_, _⟩, ⟨⟨c, rfl⟩, ⟨a, ha, rfl⟩⟩, rfl⟩
      exact ⟨c * a, I.mul_mem_left c ha, map_mul _ c a⟩
  · rintro _ ⟨a, ha, rfl⟩; exact Ideal.mem_map_of_mem _ ha

end Affinoid

end WeierstrassFraction

namespace IsWeierstrassDomain

/-- **Every Weierstrass domain of an affinoid algebra is an affinoid subdomain**, without choosing a
norm on $A$. -/
theorem exists_isAffinoidSubdomainMap
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type u} [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A)
    {U : Set (MaximalSpectrum A)} (hU : IsWeierstrassDomain K U) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B) (φ : A →ₐ[K] B),
      IsAffinoidSubdomainMap φ U := by
  obtain ⟨r, f, rfl⟩ := hU
  let _ := hA.residueNormedCommRing; let _ := hA.residueNormedAlgebra
  have := hA.isUltrametricDist_residueNormedCommRing
  have := hA.completeSpace_residueNormedCommRing
  exact ⟨WeierstrassFraction f, inferInstance, inferInstance,
    IsScalarTower.toAlgHom K A _, WeierstrassFraction.isAffinoidSubdomainMap hA⟩

end IsWeierstrassDomain

namespace IsAffinoidSubdomainMap

/-- **Any completely normed affinoid algebra representing a Weierstrass domain receives a dense
restriction map from $A$.** -/
theorem denseRange_of_isWeierstrassDomain
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B : Type u} [CommRing A] [Algebra K A]
    [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hA : IsAffinoidAlgebra K A) {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)}
    (hφ : IsAffinoidSubdomainMap φ U) (hU : IsWeierstrassDomain K U) : DenseRange φ := by
  obtain ⟨r, f, rfl⟩ := hU
  let _ := hA.residueNormedCommRing; let _ := hA.residueNormedAlgebra
  have := hA.isUltrametricDist_residueNormedCommRing
  have := hA.completeSpace_residueNormedCommRing
  have hW := WeierstrassFraction.isAffinoidSubdomainMap (f := f) hA
  let e : WeierstrassFraction f ≃ₐ[K] B := hW.algEquiv hφ
  have hcont : Continuous e.toAlgHom :=
    hA.continuous_algHom_quotient hφ.isAffinoidAlgebra e.toAlgHom
  rw [show ⇑φ = ⇑e.toAlgHom ∘ ⇑(algebraMap A (WeierstrassFraction f)) from
    funext fun a ↦ (hW.algEquiv_apply hφ a).symm]
  exact e.surjective.denseRange.comp (WeierstrassFraction.denseRange_algebraMap f) hcont

/-- Continuous maps from a completely normed affinoid algebra $B$ representing a Weierstrass domain
$U \subseteq \mathrm{Sp}(A)$ into a Hausdorff space $Z$ agreeing along $\varphi : A \to B$ agree. -/
theorem continuous_ext_of_isWeierstrassDomain
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B : Type u} [CommRing A] [Algebra K A]
    [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hA : IsAffinoidAlgebra K A) {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)}
    (hφ : IsAffinoidSubdomainMap φ U) (hU : IsWeierstrassDomain K U)
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] {g₁ g₂ : B → Z}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (heq : ∀ a : A, g₁ (φ a) = g₂ (φ a)) : g₁ = g₂ :=
  (hφ.denseRange_of_isWeierstrassDomain hA hU).equalizer hg₁ hg₂ (funext heq)

end IsAffinoidSubdomainMap

section Hierarchy

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace IsRationalDomain

/-- **Every Laurent domain of an affinoid $K$-algebra is a rational domain**, since
$L(f, g^{-1}) = W(f) \cap \bigcap_j R(1 / g_j)$. -/
theorem of_laurentDomain {A : Type*} [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A)
    {r s : ℕ} (f : Fin r → A) (g : Fin s → A) : IsRationalDomain K (laurentDomain K f g) := by
  have heq : laurentDomain K f g =
      weierstrassDomain K f ∩ ⋂ j : Fin s, rationalDomain K (g j) (fun _ : Fin 1 ↦ (1 : A)) := by
    ext x; simp only [mem_laurentDomain, Set.mem_inter_iff, mem_weierstrassDomain, Set.mem_iInter,
      mem_rationalDomain, Fin.forall_fin_one, pointNorm_one]
    exact and_congr_right' (forall_congr' fun _ ↦
      ⟨fun h1 ↦ ⟨(one_pos.trans_le h1).ne', h1⟩, fun ⟨_, h1⟩ ↦ h1⟩)
  rw [heq]
  refine (isWeierstrassDomain_weierstrassDomain f).isRationalDomain.inter hA (iInter hA fun _ ↦ ?_)
  exact isRationalDomain_rationalDomain
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)) isUnit_one)

end IsRationalDomain

private noncomputable def evalTateFinOne (a : K) (ha : ‖a‖ ≤ 1) :
    IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1) →ₐ[K] K where
  toRingHom := restrictedEval₂ (RingHom.id K) (fun _ ↦ a) (fun _ ↦ le_rfl) (fun _ ↦ ha)
  commutes' r := by simp

private noncomputable def tateFinOnePoint (a : K) (ha : ‖a‖ ≤ 1) :
    MaximalSpectrum (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)) :=
  isAffinoidAlgebra_self.maximalSpectrumComap (evalTateFinOne a ha) ⟨⊥, Ideal.bot_isMaximal⟩

private theorem pointNorm_tateFinOnePoint_X (a : K) (ha : ‖a‖ ≤ 1) :
    pointNorm K (tateFinOnePoint a ha) ⟨X 0, isRestricted_X _ 0⟩ = ‖a‖ := by
  rw [tateFinOnePoint, isAffinoidAlgebra_self.pointNorm_maximalSpectrumComap]
  have hpt := pointNorm_algebraMap (A := K) (x := ⟨⊥, Ideal.bot_isMaximal⟩)
    (evalTateFinOne a ha ⟨X 0, isRestricted_X _ 0⟩)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hpt; rw [hpt]; simp [evalTateFinOne]

/-- On $K\langle X_0 \rangle$, $L(\emptyset, X_0^{-1}) = \{x \mid |X_0(x)| = 1\}$. -/
theorem laurentDomain_unitCircle_eq :
    let T : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1) := ⟨X 0, isRestricted_X _ 0⟩
    laurentDomain K (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ T) = {x | pointNorm K x T = 1} := by
  intro T; ext x; simp only [mem_laurentDomain, Fin.forall_fin_one, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hge⟩ ↦ le_antisymm ((isAffinoidAlgebra_tate.pointNorm_le_norm x T).trans_eq
    (norm_X 0)) hge, fun heq ↦ ⟨fun i ↦ Fin.elim0 i, heq.ge⟩⟩

/-- The unit circle $\{x \in \mathrm{Sp}(K\langle X_0 \rangle) \mid |X_0(x)| = 1\}$ is nonempty. -/
theorem nonempty_laurentDomain_unitCircle :
    let T : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1) := ⟨X 0, isRestricted_X _ 0⟩
    (laurentDomain K (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ T)).Nonempty :=
  ⟨tateFinOnePoint 1 (by simp), by
    rw [laurentDomain_unitCircle_eq, Set.mem_ofPred_eq, pointNorm_tateFinOnePoint_X, norm_one]⟩

/-- On $K\langle X_0 \rangle$, for $c \in K$ with $1 < \|c\|$, the scaled disc
$W(c X_0) = \{x \mid |(c X_0)(x)| \le 1\}$ is a nonempty proper Weierstrass domain. -/
theorem nonempty_and_ne_univ_weierstrassDomain_tate_scaledX {c : K} (hc : 1 < ‖c‖) :
    let T : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1) := ⟨X 0, isRestricted_X _ 0⟩
    (weierstrassDomain K (fun _ : Fin 1 ↦ algebraMap K _ c * T)).Nonempty ∧
      weierstrassDomain K (fun _ : Fin 1 ↦ algebraMap K _ c * T) ≠ Set.univ := by
  intro T; refine ⟨⟨tateFinOnePoint 0 (by simp), fun _ ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [isAffinoidAlgebra_tate.pointNorm_mul, pointNorm_algebraMap, pointNorm_tateFinOnePoint_X]
    simp
  · have hmem : tateFinOnePoint 1 (by simp) ∈
        weierstrassDomain K (fun _ : Fin 1 ↦ algebraMap K _ c * T) := h ▸ Set.mem_univ _
    have hle := hmem 0
    rw [isAffinoidAlgebra_tate.pointNorm_mul, pointNorm_algebraMap, pointNorm_tateFinOnePoint_X,
      norm_one, mul_one] at hle
    exact hc.not_ge hle

/-- The unit circle $\{x \in \mathrm{Sp}(K\langle X_0 \rangle) \mid |X_0(x)| = 1\}$ is proper. -/
theorem laurentDomain_unitCircle_ne_univ :
    let T : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1) := ⟨X 0, isRestricted_X _ 0⟩
    laurentDomain K (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ T) ≠ Set.univ := by
  intro T h
  have hmem : tateFinOnePoint 0 (by simp) ∈
      laurentDomain K (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ T) := h ▸ Set.mem_univ _
  rw [laurentDomain_unitCircle_eq, Set.mem_ofPred_eq, pointNorm_tateFinOnePoint_X,
    norm_zero] at hmem
  exact zero_ne_one hmem

private theorem not_exists_supSeminorm_sub_inverse_lt_one_unitCircle
    {B : Type u} [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B)
    (φ : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1) →ₐ[K] B)
    (hφ : IsAffinoidSubdomainMap φ (laurentDomain K (Fin.elim0 : Fin 0 → _)
      (fun _ : Fin 1 ↦ (⟨X 0, isRestricted_X _ 0⟩ :
        IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)))))
    (f : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)) :
    ¬ supSeminorm K (φ f - Ring.inverse (φ (⟨X 0, isRestricted_X _ 0⟩ :
      IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)))) < 1 := by
  classical
  intro hsup
  let T : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1) := ⟨X 0, isRestricted_X _ 0⟩
  have hA : IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)) :=
    isAffinoidAlgebra_tate
  have hu : IsUnit (φ T) := hB.isUnit_iff_forall_pointNorm_ne_zero.mpr fun y ↦ by
    have h1 := (mem_laurentDomain.mp (hφ.range_maximalSpectrumComap_subset ⟨y, rfl⟩)).2 0
    rw [hB.pointNorm_maximalSpectrumComap] at h1; linarith
  let g : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1) := T * f - 1
  have hg_norm : 1 ≤ ‖g‖ := by simpa [g, T] using norm_constantCoeff_le g
  have hg_ne : g ≠ 0 := fun hg0 ↦ by rw [hg0, norm_zero] at hg_norm; linarith
  have hD : {t : Fin 1 →₀ ℕ | ‖coeff t (g : MvPowerSeries (Fin 1) K)‖ = ‖g‖}.Finite := by
    have h := g.2.eventually (gt_mem_nhds (norm_pos_iff.mpr hg_ne))
    simp only [Filter.eventually_cofinite, not_lt, one_pow, Finsupp.prod_fun_one, mul_one] at h
    exact h.subset fun t ht ↦ ht.ge
  obtain ⟨m, hNm, hm⟩ := IsUltrametricDist.exists_lt_norm_natCast_eq_one K
    (hD.toFinset.sup Finsupp.degree)
  have hgm (t : Fin 1 →₀ ℕ) (ht : ‖coeff t (g : MvPowerSeries (Fin 1) K)‖ = ‖g‖) (i : Fin 1) :
      t i < m :=
    (Finsupp.le_degree i t).trans_lt ((Finset.le_sup (hD.mem_toFinset.mpr ht)).trans_lt hNm)
  have : NeZero (m : K) := ⟨fun h ↦ by simp [h] at hm⟩
  have : NeZero m := ⟨fun h ↦ by simp [h] at hm⟩
  let E := CyclotomicField m K
  have : FiniteDimensional K E := IsCyclotomicExtension.finiteDimensional {m} K E
  let : NormedField E := spectralNorm.normedField K E
  let : NormedAlgebra K E := spectralNorm.normedAlgebra K E
  have : IsUltrametricDist E := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    fun a b ↦ isNonarchimedean_spectralNorm (K := K) (L := E) a b
  have : CompleteSpace E := FiniteDimensional.completeSpace K E
  have hφK (r : K) : ‖algebraMap K E r‖ = ‖r‖ := norm_algebraMap' E r
  have hmE : ‖(m : E)‖ = 1 := by rw [← map_natCast (algebraMap K E), hφK, hm]
  have hζ := IsCyclotomicExtension.zeta_spec m K E
  obtain ⟨z, hz, hz_pow, hgz⟩ :=
    exists_norm_restrictedEval₂_eq_norm (algebraMap K E) hφK hζ hmE g hgm
  let ψ : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1) →ₐ[K] E :=
    { restrictedEval₂ (algebraMap K E) z (fun r ↦ (hφK r).le) hz with
      commutes' := restrictedEval₂_algebraMap _ _ _ _ }
  let x : MaximalSpectrum (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)) :=
    ⟨RingHom.ker ψ, ψ.ker_isMaximal_of_isAlgebraic⟩
  have hx_norm (h : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)) : pointNorm K x h = ‖ψ h‖ :=
    (pointNorm_eq_spectralNorm (ψ := ψ) le_rfl h).trans
      (NormedAlgebra.norm_eq_spectralNorm K (ψ h)).symm
  obtain ⟨a, -, hz0⟩ := hz_pow 0
  have hζ1 : ‖IsCyclotomicExtension.zeta m K E‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne m)).mp
      (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
  have hxT : pointNorm K x T = 1 := by
    rw [hx_norm, show ψ T = z 0 from restrictedEval₂_X _ _ _ _ 0, hz0, norm_pow, hζ1, one_pow]
  obtain ⟨y, hy⟩ := hφ.range_maximalSpectrumComap hA ▸
    (show x ∈ laurentDomain K (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ T) by simp [hxT])
  have hyg : pointNorm K y (φ g) < 1 := by
    have hmul : φ g = φ T * (φ f - Ring.inverse (φ T)) := by
      rw [mul_sub, ← map_mul, Ring.mul_inverse_cancel _ hu]; simp [g]
    have hyT : pointNorm K y (φ T) = 1 := by
      rw [← hB.pointNorm_maximalSpectrumComap φ y T, hy, hxT]
    rw [hmul, hB.pointNorm_mul, hyT, one_mul]
    exact (hB.pointNorm_le_supSeminorm y _).trans_lt hsup
  have hxg_eq : pointNorm K x g = pointNorm K y (φ g) := by
    rw [← hy, hB.pointNorm_maximalSpectrumComap]
  linarith [hx_norm g ▸ hg_norm.trans_eq hgz.symm]

/-- **Failure of dense range for the unit-circle Laurent localization**
$K\langle X_0 \rangle \to K\langle X_0 \rangle\langle X_0^{-1} \rangle$. -/
theorem not_denseRange_algebraMap_laurentFraction_unitCircle :
    let T : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1) := ⟨X 0, isRestricted_X _ 0⟩
    ¬ DenseRange (algebraMap (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1))
      (LaurentFraction (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ T))) := by
  intro T hdense
  have hA : IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)) :=
    isAffinoidAlgebra_tate
  have hTate : IsAffinoidAlgebra K (IsRestricted.subring
      (R := IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)) (fun _ : Fin (0 + 1) ↦ 1)) :=
    hA.isRestricted_subring (τ := Fin (0 + 1))
  have hsub := LaurentFraction.isAffinoidSubdomainMap (K := K)
    (f := (Fin.elim0 : Fin 0 → _)) (g := fun _ : Fin 1 ↦ T) hA
  let I := laurentFractionIdeal (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ T)
  let q := Ideal.Quotient.mk I
  let v : LaurentFraction (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ T) :=
    Ring.inverse (algebraMap _ _ T)
  have hopen : IsOpen ((· + v) '' (q '' Metric.ball 0 1)) :=
    isOpenMap_add_right v _ (QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball)
  obtain ⟨f, ⟨_, ⟨w, hw, rfl⟩, hfw⟩⟩ := hdense.exists_mem_open hopen
    ⟨v, ⟨0, ⟨0, Metric.mem_ball_self one_pos, map_zero q⟩, zero_add v⟩⟩
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hsup : supSeminorm K (algebraMap _ _ f - v) < 1 := by
    rw [show algebraMap _ _ f - v = q w by linear_combination -hfw]
    have h1 := hTate.supSeminorm_map_le hsub.isAffinoidAlgebra (Ideal.Quotient.mkₐ K I) w
    have h2 : supSeminorm K w ≤ ‖w‖ := by
      convert IsAffinoidAlgebra.supSeminorm_le_norm (K := K) hTate w
    exact (h1.trans h2).trans_lt hw
  exact not_exists_supSeminorm_sub_inverse_lt_one_unitCircle hsub.isAffinoidAlgebra _ hsub f hsup

/-- **Strict separation of Weierstrass and Laurent domains.** On $K\langle X_0 \rangle$, the unit
circle $L(\emptyset, X_0^{-1}) = \{x \mid |X_0(x)| = 1\}$ is not a Weierstrass domain. -/
theorem not_isWeierstrassDomain_laurentDomain_unitCircle :
    let T : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1) := ⟨X 0, isRestricted_X _ 0⟩
    ¬ IsWeierstrassDomain K (laurentDomain K (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ T)) := by
  intro T hW
  have hA : IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)) :=
    isAffinoidAlgebra_tate
  obtain ⟨B, _, _, φ, hφ⟩ := hW.exists_isAffinoidSubdomainMap hA
  have hB := hφ.isAffinoidAlgebra
  let _ := hB.residueNormedCommRing; let _ := hB.residueNormedAlgebra
  have := hB.isUltrametricDist_residueNormedCommRing
  have := hB.completeSpace_residueNormedCommRing
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp (hφ.denseRange_of_isWeierstrassDomain hA hW)
    (Ring.inverse (φ T)) 1 one_pos
  rw [dist_comm, dist_eq_norm] at hf
  exact not_exists_supSeminorm_sub_inverse_lt_one_unitCircle hB φ hφ f
    ((hB.supSeminorm_le_norm _).trans_lt hf)

end Hierarchy

section PerturbationAndTransitivity

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- **Ultrametric perturbation inclusion for Weierstrass domains.** If $|(f_i - f'_i)(x)| \le 1$ at
every $x \in W(f)$, then $W(f) \subseteq W(f')$. -/
theorem weierstrassDomain_subset_of_forall_pointNorm_sub_le_one
    {A : Type*} [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A)
    {r : ℕ} {f f' : Fin r → A}
    (h : ∀ x ∈ weierstrassDomain K f, ∀ i, pointNorm K x (f i - f' i) ≤ 1) :
    weierstrassDomain K f ⊆ weierstrassDomain K f' := fun x hx i ↦ by
  rw [show f' i = f i + -(f i - f' i) by ring]
  exact (hA.pointNorm_add_le x _ _).trans
    (max_le (hx i) ((MaximalSpectrum.pointNorm_neg x _).trans_le (h x hx i)))

/-- **Ultrametric perturbation invariance for Weierstrass domains.** If $|f_i - f'_i|_{\sup} \le 1$
for every $i$, then $W(f) = W(f')$. -/
theorem weierstrassDomain_eq_of_supSeminorm_sub_le_one
    {A : Type*} [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A)
    {r : ℕ} {f f' : Fin r → A} (h : ∀ i, supSeminorm K (f i - f' i) ≤ 1) :
    weierstrassDomain K f = weierstrassDomain K f' :=
  subset_antisymm
    (weierstrassDomain_subset_of_forall_pointNorm_sub_le_one hA fun x _ i ↦
      (hA.pointNorm_le_supSeminorm x _).trans (h i))
    (weierstrassDomain_subset_of_forall_pointNorm_sub_le_one hA fun x _ i ↦ by
      rw [show f' i - f i = -(f i - f' i) by ring, MaximalSpectrum.pointNorm_neg]
      exact (hA.pointNorm_le_supSeminorm x _).trans (h i))

private theorem pointNorm_eq_of_sub_lt {A : Type*} [CommRing A] [Algebra K A]
    (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) {M : ℝ} {u u' : A}
    (hu : pointNorm K x u ≤ M) (hdiff : pointNorm K x (u - u') < M) :
    pointNorm K x u' ≤ M ∧ (pointNorm K x u = M ↔ pointNorm K x u' = M) := by
  have h1 : pointNorm K x u' ≤ M := by
    rw [show u' = u + -(u - u') by ring]
    exact (hA.pointNorm_add_le x u _).trans
      (max_le hu ((MaximalSpectrum.pointNorm_neg x _).trans_le hdiff.le))
  refine ⟨h1, ⟨fun huM ↦ le_antisymm h1 ?_, fun hu'M ↦ le_antisymm hu ?_⟩⟩
  · by_contra! hlt
    have hle := hA.pointNorm_add_le x u' (u - u')
    rw [show u' + (u - u') = u by ring, huM] at hle; exact hle.not_gt (max_lt hlt hdiff)
  · by_contra! hlt
    have hle := hA.pointNorm_add_le x u (-(u - u'))
    rw [MaximalSpectrum.pointNorm_neg, show u + -(u - u') = u' by ring, hu'M] at hle
    exact hle.not_gt (max_lt hlt hdiff)

/-- **Ultrametric perturbation stability for rational domains** (Bosch–Güntzer–Remmert). Suppose
$(g, f_1, \dots, f_m) = A$, and at every $x \in \mathrm{Sp}(A)$ let
$M(x) = \sup (\{|g(x)|\} \cup \{|f_j(x)| \mid j\})$. If $|(g - g')(x)| < M(x)$ and
$|(f_i - f'_i)(x)| < M(x)$ for all $x$ and $i$, then $(g', f'_1, \dots, f'_m) = A$ and
$R(f / g) = R(f' / g')$. -/
theorem span_eq_top_and_rationalDomain_eq_of_forall_pointNorm_sub_lt
    {A : Type*} [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A)
    {m : ℕ} {g g' : A} {f f' : Fin m → A}
    (hspan : Ideal.span (insert g (Set.range f)) = ⊤)
    (hg : ∀ x : MaximalSpectrum A, pointNorm K x (g - g') <
      sSup (insert (pointNorm K x g) (Set.range fun j ↦ pointNorm K x (f j))))
    (hf : ∀ x : MaximalSpectrum A, ∀ i : Fin m, pointNorm K x (f i - f' i) <
      sSup (insert (pointNorm K x g) (Set.range fun j ↦ pointNorm K x (f j)))) :
    Ideal.span (insert g' (Set.range f')) = ⊤ ∧
      rationalDomain K g f = rationalDomain K g' f' := by
  classical
  let M (x : MaximalSpectrum A) :=
    sSup (insert (pointNorm K x g) (Set.range fun j ↦ pointNorm K x (f j)))
  let M' (x : MaximalSpectrum A) :=
    sSup (insert (pointNorm K x g') (Set.range fun j ↦ pointNorm K x (f' j)))
  have hfin (x : MaximalSpectrum A) :
      (insert (pointNorm K x g) (Set.range fun j ↦ pointNorm K x (f j))).Finite :=
    (Set.finite_range _).insert _
  have hne (x : MaximalSpectrum A) :=
    Set.insert_nonempty (pointNorm K x g) (Set.range fun j ↦ pointNorm K x (f j))
  have hfin' (x : MaximalSpectrum A) :
      (insert (pointNorm K x g') (Set.range fun j ↦ pointNorm K x (f' j))).Finite :=
    (Set.finite_range _).insert _
  have hne' (x : MaximalSpectrum A) :=
    Set.insert_nonempty (pointNorm K x g') (Set.range fun j ↦ pointNorm K x (f' j))
  have hg_le (x : MaximalSpectrum A) : pointNorm K x g ≤ M x :=
    le_csSup (hfin x).bddAbove (Set.mem_insert _ _)
  have hf_le (x : MaximalSpectrum A) (i : Fin m) : pointNorm K x (f i) ≤ M x :=
    le_csSup (hfin x).bddAbove (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hM_pos (x : MaximalSpectrum A) : 0 < M x := by
    by_contra! hle
    refine x.isMaximal.ne_top (top_unique (hspan ▸ Ideal.span_le.mpr ?_))
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact hA.pointNorm_eq_zero_iff.mp (le_antisymm ((hg_le x).trans hle) (pointNorm_nonneg _))
    · exact hA.pointNorm_eq_zero_iff.mp (le_antisymm ((hf_le x j).trans hle) (pointNorm_nonneg _))
  have hMM' (x : MaximalSpectrum A) : M' x = M x := by
    refine le_antisymm (csSup_le (hne' x) ?_) ?_
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact (pointNorm_eq_of_sub_lt hA x (hg_le x) (hg x)).1
      · exact (pointNorm_eq_of_sub_lt hA x (hf_le x i) (hf x i)).1
    · obtain ⟨v, hv_mem, hv_max⟩ := (hfin x).toFinset.exists_max_image id
        ((hfin x).toFinset_nonempty.mpr (hne x))
      have hv_in := (hfin x).mem_toFinset.mp hv_mem
      have hv_eq : v = M x := le_antisymm (le_csSup (hfin x).bddAbove hv_in)
        (csSup_le (hne x) fun w hw ↦ hv_max w ((hfin x).mem_toFinset.mpr hw))
      rcases hv_in with rfl | ⟨i, rfl⟩
      · exact ((pointNorm_eq_of_sub_lt hA x (hg_le x) (hg x)).2.mp hv_eq).symm.trans_le
          (le_csSup (hfin' x).bddAbove (Set.mem_insert _ _))
      · exact ((pointNorm_eq_of_sub_lt hA x (hf_le x i) (hf x i)).2.mp hv_eq).symm.trans_le
          (le_csSup (hfin' x).bddAbove (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  refine ⟨?_, ?_⟩
  · by_contra htop
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ htop
    let x : MaximalSpectrum A := ⟨𝔪, h𝔪⟩
    refine (hM_pos x).not_ge (hMM' x ▸ csSup_le (hne' x) ?_)
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact (hA.pointNorm_eq_zero_iff.mpr (hle (Ideal.subset_span (Set.mem_insert _ _)))).le
    · exact (hA.pointNorm_eq_zero_iff.mpr
        (hle (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))).le
  · ext x
    have hchar : x ∈ rationalDomain K g f ↔ pointNorm K x g = M x := by
      rw [mem_rationalDomain]
      refine ⟨fun ⟨_, hle⟩ ↦ le_antisymm (hg_le x) (csSup_le (hne x) ?_),
        fun heq ↦ ⟨by linarith [hM_pos x], fun i ↦ (hf_le x i).trans_eq heq.symm⟩⟩
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact le_rfl
      · exact hle i
    have hchar' : x ∈ rationalDomain K g' f' ↔ pointNorm K x g' = M x := by
      rw [mem_rationalDomain]
      refine ⟨fun ⟨_, hle⟩ ↦ le_antisymm (pointNorm_eq_of_sub_lt hA x (hg_le x) (hg x)).1
          (hMM' x ▸ csSup_le (hne' x) ?_), fun heq ↦ ⟨by linarith [hM_pos x],
            fun i ↦ (pointNorm_eq_of_sub_lt hA x (hf_le x i) (hf x i)).1.trans_eq heq.symm⟩⟩
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact le_rfl
      · exact hle i
    rw [hchar, hchar']; exact (pointNorm_eq_of_sub_lt hA x (hg_le x) (hg x)).2

namespace IsWeierstrassDomain

/-- **Transitivity of Weierstrass domains** (Bosch–Güntzer–Remmert). If $\varphi : A \to B$
represents a Weierstrass domain $U \subseteq \mathrm{Sp}(A)$ as an affinoid subdomain and
$V \subseteq \mathrm{Sp}(B)$ is a Weierstrass domain of $\mathrm{Sp}(B)$, then
$\varphi^*(V) \subseteq \mathrm{Sp}(A)$ is a Weierstrass domain of $\mathrm{Sp}(A)$. -/
theorem image {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hA : IsAffinoidAlgebra K A) {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)}
    (hφ : IsAffinoidSubdomainMap φ U) (hU : IsWeierstrassDomain K U)
    {V : Set (MaximalSpectrum B)} (hV : IsWeierstrassDomain K V) :
    IsWeierstrassDomain K (hφ.isAffinoidAlgebra.maximalSpectrumComap φ '' V) := by
  have hB := hφ.isAffinoidAlgebra
  let _ := hB.residueNormedCommRing; let _ := hB.residueNormedAlgebra
  have := hB.isUltrametricDist_residueNormedCommRing
  have := hB.completeSpace_residueNormedCommRing
  have hdense := hφ.denseRange_of_isWeierstrassDomain hA hU
  obtain ⟨r, f, rfl⟩ := hU; obtain ⟨s, h, rfl⟩ := hV
  have happrox (j : Fin s) : ∃ a : A, ‖h j - φ a‖ ≤ 1 := by
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hdense (h j) 1 one_pos
    rw [dist_eq_norm] at ha; exact ⟨a, ha.le⟩
  choose a ha using happrox
  rw [weierstrassDomain_eq_of_supSeminorm_sub_le_one hB fun j ↦
    (hB.supSeminorm_le_norm _).trans (ha j)]
  refine ⟨r + s, Fin.append f a, ?_⟩
  rw [weierstrassDomain_append]; ext x; refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hφ.range_maximalSpectrumComap_subset ⟨y, rfl⟩, fun j ↦ by
      simpa only [mem_weierstrassDomain, Function.comp_apply,
        hB.pointNorm_maximalSpectrumComap] using hy j⟩
  · rintro ⟨hxU, hxa⟩
    obtain ⟨y, rfl⟩ := (hφ.range_maximalSpectrumComap hA).symm ▸ hxU
    exact ⟨y, fun j ↦ by simpa only [Function.comp_apply,
      hB.pointNorm_maximalSpectrumComap] using hxa j, rfl⟩

end IsWeierstrassDomain

private theorem exists_common_denom_away {A : Type*} [CommRing A] (g : A) {n : ℕ}
    (z : Fin n → Localization.Away g) :
    ∃ (N : ℕ) (a : Fin n → A), ∀ i, z i * algebraMap A (Localization.Away g) g ^ N =
      algebraMap A (Localization.Away g) (a i) := by
  induction n with
  | zero => exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨N₁, a₁, ha₁⟩ := ih (z ∘ Fin.castSucc)
    obtain ⟨p, hp⟩ := IsLocalization.surj (Submonoid.powers g) (z (Fin.last n))
    obtain ⟨k, hk⟩ := p.2.2
    have hp' : z (Fin.last n) * algebraMap A (Localization.Away g) g ^ k =
        algebraMap A (Localization.Away g) p.1 := by
      have hk' : (p.2 : A) = g ^ k := hk.symm
      rw [← map_pow, ← hk', hp]
    refine ⟨N₁ + k, Fin.snoc (fun i ↦ a₁ i * g ^ k) (p.1 * g ^ N₁), Fin.lastCases ?_ fun j ↦ ?_⟩
    · rw [Fin.snoc_last, map_mul, map_pow, pow_add, ← hp']; ring
    · rw [Fin.snoc_castSucc, map_mul, map_pow, pow_add, ← mul_assoc]
      exact congrArg (· * algebraMap A _ g ^ k) (ha₁ j)

private theorem exists_inv_le_sSup_of_span_eq_top
    {R : Type*} [CommRing R] [Algebra K R] (hR : IsAffinoidAlgebra K R)
    {n : ℕ} {v : Fin (n + 1) → R} (hspan : Ideal.span (Set.range v) = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : MaximalSpectrum R,
      C⁻¹ ≤ sSup (Set.range fun j ↦ pointNorm K y (v j)) := by
  classical
  obtain ⟨u, hu⟩ :=
    Ideal.mem_span_range_iff_exists_fun.mp (hspan ▸ Submodule.mem_top : (1 : R) ∈ _)
  let C : ℝ := 1 + ∑ j : Fin (n + 1), supSeminorm K (u j)
  have hC : 0 < C :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ supSeminorm_nonneg _)
  refine ⟨C, hC, fun y ↦ ?_⟩
  let S := Set.range fun j ↦ pointNorm K y (v j)
  have hSfin : S.Finite := Set.finite_range _
  have hSpos : 0 < sSup S := by
    by_contra! hle
    refine y.isMaximal.ne_top (top_unique (hspan ▸ Ideal.span_le.mpr ?_))
    rintro _ ⟨j, rfl⟩
    exact hR.pointNorm_eq_zero_iff.mp
      (le_antisymm ((le_csSup hSfin.bddAbove ⟨j, rfl⟩).trans hle) (pointNorm_nonneg _))
  rw [inv_le_iff_one_le_mul₀' hC]
  have hsum_le : ∀ t : Finset (Fin (n + 1)),
      pointNorm K y (∑ j ∈ t, u j * v j) ≤ ∑ j ∈ t, supSeminorm K (u j) * sSup S := by
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | insert j t hjt ih =>
      rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
      refine (hR.pointNorm_add_le y _ _).trans ((max_le_add_of_nonneg (pointNorm_nonneg _)
        (pointNorm_nonneg _)).trans (add_le_add ?_ ih))
      rw [hR.pointNorm_mul]
      exact mul_le_mul (hR.pointNorm_le_supSeminorm y (u j))
        (le_csSup hSfin.bddAbove ⟨j, rfl⟩) (pointNorm_nonneg _) (supSeminorm_nonneg _)
  calc (1 : ℝ) = pointNorm K y (∑ j, u j * v j) := by rw [hu, pointNorm_one]
    _ ≤ (∑ j, supSeminorm K (u j)) * sSup S :=
      (hsum_le Finset.univ).trans_eq (Finset.sum_mul ..).symm
    _ ≤ C * sSup S := mul_le_mul_of_nonneg_right (by simp [C]) hSpos.le

private theorem exists_algHom_rational_presentation_of_normed
    {A B : Type u} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hA : IsAffinoidAlgebra K A) {m s : ℕ} {g : A} {f : Fin m → A}
    (hspanA : Ideal.span (insert g (Set.range f)) = ⊤) {φ : A →ₐ[K] B}
    (hφ : IsAffinoidSubdomainMap φ (rationalDomain K g f))
    {k : B} {h : Fin s → B} (hspanB : Ideal.span (insert k (Set.range h)) = ⊤) :
    ∃ a : Fin (s + 1) → A,
      Ideal.span (Set.range fun j ↦ φ (a j)) = ⊤ ∧
      rationalDomain K k h = rationalDomain K (φ (a 0)) (fun i : Fin s ↦ φ (a i.succ)) := by
  classical
  have hB := hφ.isAffinoidAlgebra
  have hR_sub := RationalFraction.isAffinoidSubdomainMap hA hspanA
  have := (hA.isRestricted_subring (τ := Fin m)).isNoetherianRing
  have := IsTateRing.of_normedAlgebra K (IsRestricted.subring (R := A) (fun _ : Fin m ↦ 1))
  have : IsClosed (rationalIdeal g f : Set (IsRestricted.subring (R := A) (fun _ : Fin m ↦ 1))) :=
    isClosed_of_isNoetherian _
  let e : RationalFraction g f ≃A[K] B :=
    IsAffinoidAlgebra.toContinuousAlgEquiv (K := K) (A := RationalFraction g f) (B := B) hB
      (hR_sub.algEquiv hφ)
  have he_alg (x : A) : e (algebraMap A (RationalFraction g f) x) = φ x := by
    rw [IsAffinoidAlgebra.coe_toContinuousAlgEquiv]; exact hR_sub.algEquiv_apply hφ x
  have hφg : IsUnit (φ g) := he_alg g ▸
    (RationalFraction.isUnit_algebraMap (f := f) hspanA).map e.toAlgEquiv.toRingHom
  let awayLiftRF : Localization.Away g →+* RationalFraction g f :=
    IsLocalization.Away.lift g (RationalFraction.isUnit_algebraMap (f := f) hspanA)
  let awayToB : Localization.Away g →+* B := e.toAlgEquiv.toRingHom.comp awayLiftRF
  have hdense_loc : DenseRange awayToB := by
    change DenseRange (⇑e ∘ ⇑awayLiftRF)
    exact e.surjective.denseRange.comp
      (RationalFraction.denseRange_awayLift hA (Localization.Away g) hspanA) e.continuous
  have haway_alg (x : A) : awayToB (algebraMap A (Localization.Away g) x) = φ x := by
    simp [awayToB, awayLiftRF, he_alg]
  let kh : Fin (s + 1) → B := Fin.cons k h
  obtain ⟨C₁, hC₁_pos, hMB_ge⟩ := exists_inv_le_sSup_of_span_eq_top hB
    (by rwa [Fin.range_cons] : Ideal.span (Set.range kh) = ⊤)
  have happrox (j : Fin (s + 1)) : ∃ z : Localization.Away g, ‖kh j - awayToB z‖ < C₁⁻¹ := by
    obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp hdense_loc (kh j) C₁⁻¹ (inv_pos.mpr hC₁_pos)
    rw [dist_eq_norm] at hz; exact ⟨z, hz⟩
  choose z hz using happrox
  obtain ⟨N, a, ha⟩ := exists_common_denom_away g z
  let k' : B := awayToB (z 0); let h' : Fin s → B := fun i ↦ awayToB (z i.succ)
  have hsSup_eq (y : MaximalSpectrum B) :
      sSup (Set.range fun j ↦ pointNorm K y (kh j)) =
        sSup (insert (pointNorm K y k) (Set.range fun j ↦ pointNorm K y (h j))) := by
    congr 1; rw [show (fun j ↦ pointNorm K y (kh j)) =
      Fin.cons (pointNorm K y k) (fun j ↦ pointNorm K y (h j)) from
        funext (Fin.cases rfl fun _ ↦ rfl), Fin.range_cons]
  have hpertB := span_eq_top_and_rationalDomain_eq_of_forall_pointNorm_sub_lt hB hspanB
    (g' := k') (f' := h')
    (fun y ↦ ((hB.pointNorm_le_norm y _).trans_lt (hz 0)).trans_le (hsSup_eq y ▸ hMB_ge y))
    (fun y i ↦ ((hB.pointNorm_le_norm y _).trans_lt (hz i.succ)).trans_le (hsSup_eq y ▸ hMB_ge y))
  have hk'_mul : k' * φ g ^ N = φ (a 0) := by
    simpa [k', map_mul, map_pow, haway_alg] using congrArg awayToB (ha 0)
  have hh'_mul (i : Fin s) : h' i * φ g ^ N = φ (a i.succ) := by
    simpa [h', map_mul, map_pow, haway_alg] using congrArg awayToB (ha i.succ)
  have huN : IsUnit (φ g ^ N) := hφg.pow N
  refine ⟨a, ?_, ?_⟩
  · by_contra htop
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ htop
    let y : MaximalSpectrum B := ⟨𝔪, h𝔪⟩
    have hyu := hB.isUnit_iff_forall_pointNorm_ne_zero.mp huN y
    refine y.isMaximal.ne_top (top_unique (hpertB.1 ▸ Ideal.span_le.mpr ?_))
    rintro _ (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, ← hB.pointNorm_eq_zero_iff]
      have h0 : pointNorm K y (φ (a 0)) = 0 :=
        hB.pointNorm_eq_zero_iff.mpr (hle (Ideal.subset_span ⟨0, rfl⟩))
      rw [← hk'_mul, hB.pointNorm_mul] at h0; exact (mul_eq_zero.mp h0).resolve_right hyu
    · rw [SetLike.mem_coe, ← hB.pointNorm_eq_zero_iff]
      have h0 : pointNorm K y (φ (a i.succ)) = 0 :=
        hB.pointNorm_eq_zero_iff.mpr (hle (Ideal.subset_span ⟨i.succ, rfl⟩))
      rw [← hh'_mul i, hB.pointNorm_mul] at h0; exact (mul_eq_zero.mp h0).resolve_right hyu
  · rw [hpertB.2]; ext y
    have hyu : 0 < pointNorm K y (φ g ^ N) :=
      (pointNorm_nonneg _).lt_of_ne' (hB.isUnit_iff_forall_pointNorm_ne_zero.mp huN y)
    simp only [mem_rationalDomain, ← hk'_mul, ← hh'_mul, hB.pointNorm_mul]
    exact ⟨fun ⟨hk0, hle⟩ ↦ ⟨mul_ne_zero hk0 hyu.ne', fun i ↦
        mul_le_mul_of_nonneg_right (hle i) hyu.le⟩,
      fun ⟨hk0, hle⟩ ↦ ⟨fun h0 ↦ hk0 (by simp [h0]), fun i ↦ le_of_mul_le_mul_right (hle i) hyu⟩⟩

private theorem image_rationalDomain_of_algHom_presentation
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hA : IsAffinoidAlgebra K A) {m s : ℕ} {g : A} {f : Fin m → A}
    (hspanA : Ideal.span (insert g (Set.range f)) = ⊤) {φ : A →ₐ[K] B}
    (hφ : IsAffinoidSubdomainMap φ (rationalDomain K g f))
    (a : Fin (s + 1) → A) (hspan_φa : Ideal.span (Set.range fun j ↦ φ (a j)) = ⊤) :
    IsRationalDomain K (hφ.isAffinoidAlgebra.maximalSpectrumComap φ ''
      rationalDomain K (φ (a 0)) (fun i : Fin s ↦ φ (a i.succ))) := by
  have hB := hφ.isAffinoidAlgebra
  obtain ⟨C₂, hC₂_pos, hMB_a⟩ := exists_inv_le_sSup_of_span_eq_top hB hspan_φa
  obtain ⟨d, hd_pos, hd1⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC₂_pos) hd1
  let c : K := d ^ p
  have hc_ne : c ≠ 0 := pow_ne_zero p (norm_pos_iff.mp hd_pos)
  have hc_le : ‖c‖ ≤ C₂⁻¹ := (norm_pow d p).trans_le hp.le
  let G : A := g * a 0
  let F : Fin (s + (m + m)) → A := Fin.append (fun i : Fin s ↦ g * a i.succ)
    (Fin.append (fun j : Fin m ↦ a 0 * f j) (fun j : Fin m ↦ algebraMap K A c * f j))
  have hGF_span : Ideal.span (insert G (Set.range F)) = ⊤ := by
    by_contra htop
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ htop
    let x : MaximalSpectrum A := ⟨𝔪, h𝔪⟩
    have hG0 : pointNorm K x G = 0 :=
      hA.pointNorm_eq_zero_iff.mpr (hle (Ideal.subset_span (Set.mem_insert _ _)))
    have hF0 (idx : Fin (s + (m + m))) : pointNorm K x (F idx) = 0 :=
      hA.pointNorm_eq_zero_iff.mpr (hle (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨idx, rfl⟩)))
    have hf0 (j : Fin m) : pointNorm K x (f j) = 0 := by
      have h0 := hF0 (Fin.natAdd s (Fin.natAdd m j))
      simp only [F, Fin.append_right, hA.pointNorm_mul, pointNorm_algebraMap] at h0
      exact (mul_eq_zero.mp h0).resolve_left (norm_ne_zero_iff.mpr hc_ne)
    have hg_ne0 : pointNorm K x g ≠ 0 := fun hg0 ↦ x.isMaximal.ne_top <| top_unique <|
      hspanA ▸ Ideal.span_le.mpr (by
        rintro _ (rfl | ⟨j, rfl⟩)
        · exact hA.pointNorm_eq_zero_iff.mp hg0
        · exact hA.pointNorm_eq_zero_iff.mp (hf0 j))
    obtain ⟨y, hyx⟩ := (hφ.range_maximalSpectrumComap hA).symm ▸
      (mem_rationalDomain.mpr ⟨hg_ne0, fun j ↦ (hf0 j).trans_le (pointNorm_nonneg _)⟩ : x ∈ _)
    have hga0 (j : Fin (s + 1)) : pointNorm K x (a j) = 0 := Fin.cases
      (by rw [hA.pointNorm_mul] at hG0; exact (mul_eq_zero.mp hG0).resolve_left hg_ne0)
      (fun i ↦ by
        have h0 := hF0 (Fin.castAdd (m + m) i)
        simp only [F, Fin.append_left, hA.pointNorm_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left hg_ne0) j
    refine (inv_pos.mpr hC₂_pos).not_ge ((hMB_a y).trans (csSup_le (Set.range_nonempty _) ?_))
    rintro _ ⟨j, rfl⟩; dsimp only; rw [← hB.pointNorm_maximalSpectrumComap, hyx]; exact (hga0 j).le
  rw [isRationalDomain_iff]; refine ⟨s + (m + m), G, F, hGF_span, ?_⟩; ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    have hxU := mem_rationalDomain.mp (hφ.range_maximalSpectrumComap_subset ⟨y, rfl⟩)
    rw [mem_rationalDomain] at hy ⊢; simp only [hB.pointNorm_maximalSpectrumComap] at hxU
    have ha0_pos : 0 < pointNorm K y (φ (a 0)) := (pointNorm_nonneg _).lt_of_ne' hy.1
    have ha0_max : sSup (Set.range fun j : Fin (s + 1) ↦ pointNorm K y (φ (a j))) =
        pointNorm K y (φ (a 0)) := le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact Fin.cases le_rfl hy.2 j))
      (le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩)
    have hc_le_a0 : ‖c‖ ≤ pointNorm K y (φ (a 0)) := hc_le.trans (ha0_max ▸ hMB_a y)
    have hG_y : pointNorm K (hB.maximalSpectrumComap φ y) G =
        pointNorm K y (φ g) * pointNorm K y (φ (a 0)) := by
      rw [hA.pointNorm_mul, hB.pointNorm_maximalSpectrumComap, hB.pointNorm_maximalSpectrumComap]
    refine ⟨hG_y ▸ mul_ne_zero hxU.1 hy.1, fun idx ↦ ?_⟩
    rw [hG_y]; refine Fin.addCases (fun i ↦ ?_) (Fin.addCases (fun j ↦ ?_) fun j ↦ ?_) idx
    · simp only [F, Fin.append_left, hA.pointNorm_mul, hB.pointNorm_maximalSpectrumComap]
      exact mul_le_mul_of_nonneg_left (hy.2 i) (pointNorm_nonneg _)
    · simp only [F, Fin.append_right, Fin.append_left, hA.pointNorm_mul,
        hB.pointNorm_maximalSpectrumComap]
      rw [mul_comm (pointNorm K y (φ g))]
      exact mul_le_mul_of_nonneg_left (hxU.2 j) (pointNorm_nonneg _)
    · simp only [F, Fin.append_right, hA.pointNorm_mul, hB.pointNorm_maximalSpectrumComap]
      rw [AlgHom.commutes, pointNorm_algebraMap, mul_comm (pointNorm K y (φ g))]
      exact mul_le_mul hc_le_a0 (hxU.2 j) (pointNorm_nonneg _) ha0_pos.le
  · intro hxGF; rw [mem_rationalDomain] at hxGF
    have hG_mul : pointNorm K x G = pointNorm K x g * pointNorm K x (a 0) :=
      hA.pointNorm_mul x g (a 0)
    have hg_pos : 0 < pointNorm K x g :=
      (pointNorm_nonneg _).lt_of_ne' fun h0 ↦ hxGF.1 (by rw [hG_mul, h0, zero_mul])
    have ha0_pos : 0 < pointNorm K x (a 0) :=
      (pointNorm_nonneg _).lt_of_ne' fun h0 ↦ hxGF.1 (by rw [hG_mul, h0, mul_zero])
    have hxU : x ∈ rationalDomain K g f := mem_rationalDomain.mpr ⟨hg_pos.ne', fun j ↦ by
      have hle := hxGF.2 (Fin.natAdd s (Fin.castAdd m j))
      simp only [F, Fin.append_right, Fin.append_left, hA.pointNorm_mul, hG_mul] at hle
      rw [mul_comm (pointNorm K x g)] at hle; exact le_of_mul_le_mul_left hle ha0_pos⟩
    obtain ⟨y, hyx⟩ := (hφ.range_maximalSpectrumComap hA).symm ▸ hxU
    refine ⟨y, mem_rationalDomain.mpr ⟨by
      rw [← hB.pointNorm_maximalSpectrumComap, hyx]; exact ha0_pos.ne', fun i ↦ ?_⟩, hyx⟩
    rw [← hB.pointNorm_maximalSpectrumComap, ← hB.pointNorm_maximalSpectrumComap, hyx]
    have hle := hxGF.2 (Fin.castAdd (m + m) i)
    simp only [F, Fin.append_left, hA.pointNorm_mul, hG_mul] at hle
    exact le_of_mul_le_mul_left hle hg_pos

namespace IsRationalDomain

/-- **Transitivity of rational domains** (Bosch–Güntzer–Remmert). If $\varphi : A \to B$
represents a rational domain $U \subseteq \mathrm{Sp}(A)$ as an affinoid subdomain and
$V \subseteq \mathrm{Sp}(B)$ is a rational domain of $\mathrm{Sp}(B)$, then the image
$\varphi^*(V) \subseteq \mathrm{Sp}(A)$ is a rational domain of $\mathrm{Sp}(A)$. -/
theorem image {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hA : IsAffinoidAlgebra K A) {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)}
    (hφ : IsAffinoidSubdomainMap φ U) (hU : IsRationalDomain K U)
    {V : Set (MaximalSpectrum B)} (hV : IsRationalDomain K V) :
    IsRationalDomain K (hφ.isAffinoidAlgebra.maximalSpectrumComap φ '' V) := by
  have hB := hφ.isAffinoidAlgebra
  obtain ⟨m, g, f, hspanA, rfl⟩ := isRationalDomain_iff.mp hU
  obtain ⟨s, k, h, hspanB, rfl⟩ := isRationalDomain_iff.mp hV
  let _ := hA.residueNormedCommRing; let _ := hA.residueNormedAlgebra
  have := hA.isUltrametricDist_residueNormedCommRing
  have := hA.completeSpace_residueNormedCommRing
  let _ := hB.residueNormedCommRing; let _ := hB.residueNormedAlgebra
  have := hB.isUltrametricDist_residueNormedCommRing
  have := hB.completeSpace_residueNormedCommRing
  obtain ⟨a, hspan_φa, hV_eq⟩ := exists_algHom_rational_presentation_of_normed hA hspanA hφ hspanB
  rw [hV_eq]; exact image_rationalDomain_of_algHom_presentation hA hspanA hφ a hspan_φa

end IsRationalDomain

end PerturbationAndTransitivity

end TauCeti
