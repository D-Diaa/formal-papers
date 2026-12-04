module

public import PaperLib.FieldTheory.Finite.DifferentialUniformity
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import PaperLib.FieldTheory.Finite.PermutationPolynomial
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.FieldTheory.Finite.PowerSums

/-!
# Sum-Free Functions over Finite Vector Spaces and Carlet's Conjecture

Let $F$ be a field and let $V$ be a finite $F$-vector space. A map $f : V \to W$ into an additive
commutative monoid $W$ is *$k$-th order sum-free* over $F$
(`PaperLib.AffineSubspace.IsSumFree F k f`) if $\sum_{x \in A} f(x) \neq 0$ for every nonempty
$k$-dimensional $F$-affine subspace $A \subseteq V$. This module develops $k$-th order sum-free
maps, their relation to almost perfect nonlinear (APN) maps (`Function.IsAPN`), reciprocal power
maps $g_s(x) = (x^s)^{-1}$ ($0^{-1} = 0$), non-sum-free order sets $\mathcal{K}(E / F)$ and
$\mathcal{K}_n$, and Carlet's binary inverse sum-freedom conjecture.

## Main declarations

- `PaperLib.AffineSubspace.IsSumFree`,
  `PaperLib.AffineSubspace.isSumFree_iff_forall_submodule`,
  `PaperLib.AffineSubspace.isSumFree_comp_affineEquiv_iff`,
  `PaperLib.AffineSubspace.isSumFree_comp_linearEquiv_iff`,
  `PaperLib.AffineSubspace.isSumFree_comp_injective`,
  `PaperLib.AffineSubspace.isSumFree_of_finrank_lt`: $k$-th order sum-free maps, coset
  characterization, equivalence invariance, and dimension bound.
- `PaperLib.AffineSubspace.isSumFree_zero_iff`,
  `PaperLib.AffineSubspace.isSumFree_zmod_two_one_iff_injective`,
  `PaperLib.AffineSubspace.isSumFree_zmod_two_one_iff_bijective`,
  `PaperLib.AffineSubspace.isSumFree_zmod_two_two_iff_isAPN`,
  `PaperLib.AffineSubspace.isSumFree_finrank_iff`,
  `PaperLib.AffineSubspace.isSumFree_finrank_eval_iff_coeff_ne_zero`,
  `PaperLib.AffineSubspace.isSumFree_finrank_eval_iff_natDegree_eq`: characterizations at orders
  $0, 1, 2, \dim_F V$ and for polynomials over finite fields.
- `PaperLib.FiniteField.invPowFun`, `PaperLib.FiniteField.mulInvFun`,
  `PaperLib.FiniteField.invPowFun_eq_pow`, `PaperLib.FiniteField.mulInvFun_eq_pow`,
  `PaperLib.FiniteField.isSumFree_invPowFun_iff_of_algEquiv`: reciprocal power maps, monomial
  representations, and `AlgEquiv` invariance.
- `PaperLib.FiniteField.nonSumFreeOrders`, `PaperLib.FiniteField.nonSumFreeOrders_congr`,
  `PaperLib.FiniteField.binaryNonSumFreeOrders`,
  `PaperLib.FiniteField.nonSumFreeOrders_zmod_two_eq`,
  `PaperLib.FiniteField.binaryNonSumFreeOrders_two`: $q$-ary and binary non-sum-free order sets and
  canonical field-isomorphism transfer.
- `PaperLib.FiniteField.carletInverseSumFreeConjectureAt`,
  `PaperLib.FiniteField.carletInverseSumFreeConjecture`: Carlet's binary inverse sum-freedom
  conjecture at degree $n$ and for all odd $n \ge 7$.

## References

- C. Carlet, "On the vector subspaces of $\mathbb{F}_{2^n}$ over which the multiplicative inverse
  function sums to zero", *Designs, Codes and Cryptography* (2024),
  doi:10.1007/s10623-024-01531-6.
- C. Carlet, "Two Generalizations of Almost Perfect Nonlinearity", *Journal of Cryptology* 38
  (2025), no. 2, doi:10.1007/s00145-025-09538-5.
- C. Carlet and X.-D. Hou, "More on the sum-freedom of the multiplicative inverse function",
  *Designs, Codes and Cryptography* (2025), doi:10.1007/s10623-025-01712-x.
- R. Lidl and H. Niederreiter, *Introduction to Finite Fields and their Applications*, Cambridge
  University Press (1994), doi:10.1017/cbo9781139172769.
-/

public section

open Finset Polynomial

/-! ### 1. Sum-Free Functions on Finite Vector Spaces -/

namespace PaperLib.AffineSubspace

open _root_.AffineSubspace

section DefsAndInvariance
variable (F : Type*) [Field F] {V W : Type*} [AddCommGroup V] [Module F V] [Finite V]
  [AddCommMonoid W]

/-- A map $f : V \to W$ from a finite $F$-vector space $V$ into an additive commutative monoid $W$
is *$k$-th order sum-free* over $F$ if $\sum_{x \in A} f(x) \neq 0$ for every nonempty $F$-affine
subspace $A \subseteq V$ whose direction has $F$-dimension $k$. -/
def IsSumFree (k : ℕ) (f : V → W) : Prop :=
  ∀ A : _root_.AffineSubspace F V, (A : Set V).Nonempty → Module.finrank F A.direction = k →
    ∑ x ∈ (Set.toFinite (A : Set V)).toFinset, f x ≠ 0

/-- Definitional unfolding of `PaperLib.AffineSubspace.IsSumFree`. -/
theorem isSumFree_def (k : ℕ) (f : V → W) :
    IsSumFree F k f = ∀ A : _root_.AffineSubspace F V, (A : Set V).Nonempty →
      Module.finrank F A.direction = k →
        ∑ x ∈ (Set.toFinite (A : Set V)).toFinset, f x ≠ 0 := by rfl

variable {F}

/-- Equivalence characterization of `PaperLib.AffineSubspace.IsSumFree`. -/
@[grind =] theorem isSumFree_iff {k : ℕ} {f : V → W} :
    IsSumFree F k f ↔ ∀ A : _root_.AffineSubspace F V, (A : Set V).Nonempty →
      Module.finrank F A.direction = k →
        ∑ x ∈ (Set.toFinite (A : Set V)).toFinset, f x ≠ 0 := Iff.rfl

private lemma sum_toFinset_mk'_eq (a : V) (E : Submodule F V) (f : V → W) :
    ∑ x ∈ (Set.toFinite (mk' a E : Set V)).toFinset, f x =
      ∑ u ∈ (Set.toFinite (E : Set V)).toFinset, f (a + u) :=
  (Finset.sum_bij (fun u _ ↦ a + u)
    (fun u hu ↦ by
      rw [Set.Finite.mem_toFinset] at hu ⊢
      change a + u ∈ mk' a E
      rw [mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact hu)
    (fun _ _ _ _ h ↦ add_left_cancel h)
    (fun x hx ↦ by
      rw [Set.Finite.mem_toFinset] at hx
      refine ⟨x - a, (Set.Finite.mem_toFinset _).mpr ?_, add_sub_cancel a x⟩
      change x - a ∈ E
      rw [← vsub_eq_sub, ← mem_mk']
      exact hx)
    (fun _ _ ↦ rfl)).symm

/-- Coset reformulation of `PaperLib.AffineSubspace.IsSumFree`: $f : V \to W$ is $k$-th order
sum-free over $F$ if and only if $\sum_{u \in E} f(a + u) \neq 0$ for every translation $a \in V$
and every $k$-dimensional $F$-linear subspace $E \subseteq V$. -/
theorem isSumFree_iff_forall_submodule {k : ℕ} {f : V → W} :
    IsSumFree F k f ↔
      ∀ (a : V) (E : Submodule F V), Module.finrank F E = k →
        ∑ u ∈ (Set.toFinite (E : Set V)).toFinset, f (a + u) ≠ 0 := by
  rw [isSumFree_iff]
  refine ⟨fun hf a E hE ↦ ?_, fun h A hAne hdim ↦ ?_⟩
  · rw [← sum_toFinset_mk'_eq a E f]
    exact hf (mk' a E) ⟨a, self_mem_mk' a E⟩ (by rw [direction_mk', hE])
  · obtain ⟨a, ha⟩ := hAne
    have hA : A = mk' a A.direction :=
      (ext_of_direction_eq (direction_mk' a A.direction)
        ⟨a, Set.mem_inter (self_mem_mk' a A.direction) ha⟩).symm
    have hset : (Set.toFinite (A : Set V)).toFinset =
        (Set.toFinite (mk' a A.direction : Set V)).toFinset := by
      ext x; simp only [Set.Finite.mem_toFinset, SetLike.mem_coe]; conv_lhs => rw [hA]
    rw [hset, sum_toFinset_mk'_eq]
    exact h a A.direction hdim

/-- Applying `PaperLib.AffineSubspace.IsSumFree` to a coset $a + E$ of a $k$-dimensional submodule
$E$ with `[Fintype E]` yields $\sum_{u : E} f(a + u) \neq 0$. -/
theorem IsSumFree.sum_coe_add_ne_zero {k : ℕ} {f : V → W} (hf : IsSumFree F k f) (a : V)
    {E : Submodule F V} [Fintype E] (hE : Module.finrank F E = k) :
    ∑ u : E, f (a + u) ≠ 0 := by
  have hsum : (∑ u : E, f (a + u)) = ∑ u ∈ (Set.toFinite (E : Set V)).toFinset, f (a + u) :=
    Finset.sum_bij (fun u _ ↦ (u : V))
      (fun u _ ↦ (Set.Finite.mem_toFinset _).mpr u.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Set.Finite.mem_toFinset _).mp hv⟩, mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  exact isSumFree_iff_forall_submodule.mp hf a E hE

/-- Applying `PaperLib.AffineSubspace.IsSumFree` to a $k$-dimensional submodule $E$ with
`[Fintype E]` at shift $0$ yields $\sum_{u : E} f(u) \neq 0$. -/
theorem IsSumFree.sum_coe_ne_zero {k : ℕ} {f : V → W} (hf : IsSumFree F k f)
    {E : Submodule F V} [Fintype E] (hE : Module.finrank F E = k) :
    ∑ u : E, f u ≠ 0 := by
  simpa using hf.sum_coe_add_ne_zero 0 hE

/-- When $\dim_F V < k$, every map $f : V \to W$ is vacuously $k$-th order sum-free over $F$. -/
theorem isSumFree_of_finrank_lt {k : ℕ} (hk : Module.finrank F V < k) (f : V → W) :
    IsSumFree F k f := by
  rw [isSumFree_iff_forall_submodule]
  intro a E hE
  have hle : Module.finrank F E ≤ Module.finrank F V := Submodule.finrank_le E
  omega

private lemma isSumFree_comp_affineEquiv {V' : Type*} [AddCommGroup V'] [Module F V'] [Finite V']
    {k : ℕ} {f : V → W} (hf : IsSumFree F k f) (e : V' ≃ᵃ[F] V) :
    IsSumFree F k (f ∘ e) := by
  rw [isSumFree_iff_forall_submodule] at hf ⊢
  intro a' E' hE'
  have hmap_dim : Module.finrank F (E'.map e.linear.toLinearMap) = k := by
    rw [LinearEquiv.finrank_map_eq, hE']
  have hsum :
      ∑ u' ∈ (Set.toFinite (E' : Set V')).toFinset, f (e (a' + u')) =
        ∑ u ∈ (Set.toFinite (E'.map e.linear.toLinearMap : Set V)).toFinset, f (e a' + u) :=
    Finset.sum_bij (fun u' _ ↦ e.linear u')
      (fun u' hu' ↦ (Set.Finite.mem_toFinset _).mpr
        (Submodule.mem_map_of_mem ((Set.Finite.mem_toFinset _).mp hu')))
      (fun _ _ _ _ h ↦ e.linear.injective h)
      (fun u hu ↦ by
        rcases Submodule.mem_map.mp ((Set.Finite.mem_toFinset _).mp hu) with ⟨u', hu'E, rfl⟩
        exact ⟨u', (Set.Finite.mem_toFinset _).mpr hu'E, rfl⟩)
      (fun u' _ ↦ by
        have haff : e (u' +ᵥ a') = e.linear u' +ᵥ e a' := e.map_vadd a' u'
        simpa [vadd_eq_add, add_comm] using congrArg f haff)
  change ∑ u' ∈ _, f (e (a' + u')) ≠ 0
  rw [hsum]
  exact hf (e a') (E'.map e.linear.toLinearMap) hmap_dim

/-- Precomposing with an $F$-affine equivalence $e : V' \simeq_{\mathrm{aff}} V$ preserves $k$-th
order sum-freedom over $F$. -/
theorem isSumFree_comp_affineEquiv_iff {V' : Type*} [AddCommGroup V'] [Module F V'] [Finite V']
    {k : ℕ} {f : V → W} (e : V' ≃ᵃ[F] V) :
    IsSumFree F k (f ∘ e) ↔ IsSumFree F k f := by
  refine ⟨fun h ↦ ?_, fun h ↦ isSumFree_comp_affineEquiv h e⟩
  have heq : f = (f ∘ e) ∘ e.symm := by ext x; simp
  rw [heq]
  exact isSumFree_comp_affineEquiv h e.symm

/-- Precomposing with an $F$-linear equivalence $e : V' \simeq_F V$ preserves $k$-th order
sum-freedom over $F$. -/
theorem isSumFree_comp_linearEquiv_iff {V' : Type*} [AddCommGroup V'] [Module F V'] [Finite V']
    {k : ℕ} {f : V → W} (e : V' ≃ₗ[F] V) :
    IsSumFree F k (f ∘ e) ↔ IsSumFree F k f :=
  isSumFree_comp_affineEquiv_iff e.toAffineEquiv

/-- Postcomposing with an injective additive monoid homomorphism $\psi : W \to+ W'$ preserves
$k$-th order sum-freedom over $F$. -/
theorem isSumFree_comp_injective {W' : Type*} [AddCommMonoid W'] {k : ℕ} {f : V → W}
    (ψ : W →+ W') (hψ : Function.Injective ψ) :
    IsSumFree F k (ψ ∘ f) ↔ IsSumFree F k f := by
  rw [isSumFree_iff, isSumFree_iff]
  refine forall_congr' fun A ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  change (∑ x ∈ _, ψ (f x)) ≠ 0 ↔ (∑ x ∈ _, f x) ≠ 0
  rw [← map_sum ψ, ← map_zero ψ, hψ.ne_iff]

/-- Postcomposing with an additive equivalence $e : W \simeq+ W'$ preserves $k$-th order
sum-freedom over $F$. -/
theorem isSumFree_comp_addEquiv_iff {W' : Type*} [AddCommMonoid W'] {k : ℕ} {f : V → W}
    (e : W ≃+ W') : IsSumFree F k (e ∘ f) ↔ IsSumFree F k f :=
  isSumFree_comp_injective e.toAddMonoidHom e.injective

end DefsAndInvariance

section FilterAPI
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype V] [AddCommMonoid W]

/-- Applying `PaperLib.AffineSubspace.IsSumFree` to a nonempty $k$-dimensional $F$-affine subspace
$A$ with any decidable membership instance yields a nonzero sum over
`Finset.univ.filter (· ∈ A)`. -/
theorem IsSumFree.sum_filter_ne_zero {k : ℕ} {f : V → W} (hf : IsSumFree F k f)
    {A : _root_.AffineSubspace F V} [DecidablePred (· ∈ A)] (hAne : (A : Set V).Nonempty)
    (hdim : Module.finrank F A.direction = k) :
    ∑ x ∈ Finset.univ.filter (· ∈ A), f x ≠ 0 := by
  have hset : Finset.univ.filter (· ∈ A) = (Set.toFinite (A : Set V)).toFinset := by
    ext x; simp
  rw [hset]
  exact hf A hAne hdim

private lemma sum_filter_mem_submodule_eq_toFinset (E : Submodule F V) [DecidablePred (· ∈ E)]
    (g : V → W) :
    ∑ u ∈ Finset.univ.filter (· ∈ E), g u =
      ∑ u ∈ (Set.toFinite (E : Set V)).toFinset, g u := by
  congr 1; ext u; simp

/-- Decidable-membership coset characterization of `PaperLib.AffineSubspace.IsSumFree`. -/
theorem isSumFree_iff_forall_submodule_decidable {k : ℕ} {f : V → W} :
    IsSumFree F k f ↔
      ∀ (a : V) (E : Submodule F V) [DecidablePred (· ∈ E)], Module.finrank F E = k →
        ∑ u ∈ Finset.univ.filter (· ∈ E), f (a + u) ≠ 0 := by
  rw [isSumFree_iff_forall_submodule]
  refine forall_congr' fun a ↦ ⟨fun h E _ hE ↦ ?_, fun h E hE ↦ ?_⟩
  · rw [sum_filter_mem_submodule_eq_toFinset]; exact h E hE
  · let _ := Classical.decPred (· ∈ E)
    rw [← sum_filter_mem_submodule_eq_toFinset]; exact h E hE

/-- Applying `PaperLib.AffineSubspace.IsSumFree` to a coset $a + E$ of a $k$-dimensional submodule
$E$ with decidable membership yields a nonzero filtered sum. -/
theorem IsSumFree.sum_filter_add_ne_zero {k : ℕ} {f : V → W} (hf : IsSumFree F k f) (a : V)
    {E : Submodule F V} [DecidablePred (· ∈ E)] (hE : Module.finrank F E = k) :
    ∑ u ∈ Finset.univ.filter (· ∈ E), f (a + u) ≠ 0 := by
  rw [sum_filter_mem_submodule_eq_toFinset]
  exact isSumFree_iff_forall_submodule.mp hf a E hE

/-- Applying `PaperLib.AffineSubspace.IsSumFree` to a $k$-dimensional submodule $E$ (at shift
$a = 0$) with decidable membership yields a nonzero filtered sum. -/
theorem IsSumFree.sum_filter_submodule_ne_zero {k : ℕ} {f : V → W} (hf : IsSumFree F k f)
    {E : Submodule F V} [DecidablePred (· ∈ E)] (hE : Module.finrank F E = k) :
    ∑ u ∈ Finset.univ.filter (· ∈ E), f u ≠ 0 := by simpa using hf.sum_filter_add_ne_zero 0 hE

end FilterAPI

end PaperLib.AffineSubspace

/-! ### 2. Characterizations at Orders $0$, $1$, $2$, and $\dim_F V$ -/

namespace PaperLib.AffineSubspace

open _root_.AffineSubspace

section LowAndTopOrders

/-- A map $f : V \to W$ is $0$-th order sum-free over $F$ if and only if $f(x) \neq 0$ for every
$x \in V$. -/
theorem isSumFree_zero_iff {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    [AddCommMonoid W] {f : V → W} :
    IsSumFree F 0 f ↔ ∀ x : V, f x ≠ 0 := by
  rw [isSumFree_iff_forall_submodule]
  have hbot : ∀ a : V,
      ∑ u ∈ (Set.toFinite ((⊥ : Submodule F V) : Set V)).toFinset, f (a + u) = f a := fun a ↦ by
    have hf_eq : (Set.toFinite ((⊥ : Submodule F V) : Set V)).toFinset = ({0} : Finset V) := by
      ext u; simp
    rw [hf_eq, sum_singleton, add_zero]
  refine ⟨fun h x ↦ hbot x ▸ h x ⊥ (finrank_bot F V), fun h a E hE ↦ ?_⟩
  have hbotE : E = ⊥ := Submodule.finrank_eq_zero.mp hE
  have hset : (Set.toFinite (E : Set V)).toFinset =
      (Set.toFinite ((⊥ : Submodule F V) : Set V)).toFinset := by
    ext u; simp [hbotE]
  rw [hset, hbot]
  exact h a

private lemma zmod_two_eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private lemma zmod_two_mem_span_singleton {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v x : V} :
    x ∈ Submodule.span (ZMod 2) ({v} : Set V) ↔ x = 0 ∨ x = v := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exact Or.inl (by rw [← hc, zero_smul])
    · exact Or.inr (by rw [← hc, one_smul])
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private lemma zmod_two_add_eq_zero_iff {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {x y : W} : x + y = 0 ↔ x = y := by
  have hself : y + y = 0 := by
    calc
      y + y = (1 : ZMod 2) • y + (1 : ZMod 2) • y := by rw [one_smul]
      _ = ((1 : ZMod 2) + 1) • y := (add_smul 1 1 y).symm
      _ = 0 := by rw [show ((1 : ZMod 2) + 1) = 0 by decide, zero_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hself⟩
  rw [← neg_eq_iff_add_eq_zero.mpr hself]
  exact eq_neg_of_add_eq_zero_left h

/-- Over `ZMod 2`, a map $f : V \to W$ between `ZMod 2`-vector spaces ($V$ finite) is $1$-st order
sum-free if and only if $f$ is injective. -/
theorem isSumFree_zmod_two_one_iff_injective {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] [AddCommGroup W] [Module (ZMod 2) W] {f : V → W} :
    IsSumFree (ZMod 2) 1 f ↔ Function.Injective f := by
  classical
  rw [isSumFree_iff_forall_submodule]
  have hspan_sum : ∀ (a v : V), v ≠ 0 →
      ∑ u ∈ (Set.toFinite (Submodule.span (ZMod 2) ({v} : Set V) : Set V)).toFinset,
          f (a + u) =
        f a + f (a + v) := fun a v hv ↦ by
    have hset : (Set.toFinite (Submodule.span (ZMod 2) ({v} : Set V) : Set V)).toFinset =
        ({0, v} : Finset V) := by
      ext u; simp [zmod_two_mem_span_singleton]
    rw [hset, sum_pair hv.symm, add_zero]
  refine ⟨fun hf x y hxy ↦ ?_, fun hinj a E hE ↦ ?_⟩
  · by_contra hne
    have hv0 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hsum := hf x (Submodule.span (ZMod 2) ({y - x} : Set V)) (finrank_span_singleton hv0)
    rw [hspan_sum x (y - x) hv0, add_sub_cancel, ne_eq, zmod_two_add_eq_zero_iff] at hsum
    exact hsum hxy
  · let b := Module.finBasisOfFinrankEq (ZMod 2) E hE
    have hb0 : (b 0 : V) ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
    have hspan : Submodule.span (ZMod 2) ({(b 0 : V)} : Set V) = E :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem (b 0 : V) E).mpr (b 0).2)
        (by rw [finrank_span_singleton hb0, hE])
    have hset : (Set.toFinite (E : Set V)).toFinset =
        (Set.toFinite (Submodule.span (ZMod 2) ({(b 0 : V)} : Set V) : Set V)).toFinset := by
      ext u; simp [hspan]
    rw [hset, hspan_sum a (b 0) hb0, ne_eq, zmod_two_add_eq_zero_iff]
    exact fun heq ↦ hb0 (add_left_cancel ((hinj heq).symm.trans (add_zero a).symm))

/-- Over `ZMod 2`, when $V$ and $W$ are finite `ZMod 2`-vector spaces of equal cardinality, a map
$f : V \to W$ is $1$-st order sum-free if and only if $f$ is bijective. -/
theorem isSumFree_zmod_two_one_iff_bijective {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    (hcard : Nat.card V = Nat.card W) {f : V → W} :
    IsSumFree (ZMod 2) 1 f ↔ Function.Bijective f := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [isSumFree_zmod_two_one_iff_injective, Fintype.bijective_iff_injective_and_card,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact ⟨fun h ↦ ⟨h, hcard⟩, fun h ↦ h.1⟩

/-- Over `ZMod 2`, a self-map $f : V \to V$ on a finite `ZMod 2`-vector space is $1$-st order
sum-free if and only if $f$ is bijective. -/
theorem isSumFree_zmod_two_one_self_iff_bijective {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] {f : V → V} : IsSumFree (ZMod 2) 1 f ↔ Function.Bijective f :=
  isSumFree_zmod_two_one_iff_bijective rfl

private lemma zmod_two_span_pair_mem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {a u x : V} :
    x ∈ Submodule.span (ZMod 2) ({a, u} : Set V) ↔ x = 0 ∨ x = a ∨ x = u ∨ x = a + u := by
  rw [Submodule.mem_span_pair]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, d, rfl⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one d with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

private lemma zmod_two_finrank_span_pair {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {a u : V} (ha : a ≠ 0) (hu : u ≠ 0) (hua : u ≠ a) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, u} : Set V)) = 2 := by
  have hli : LinearIndependent (ZMod 2) ![a, u] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • a + g 1 • u = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg01 : g 0 = 0 ∧ g 1 = 0 := by
      rcases zmod_two_eq_zero_or_one (g 0) with hg0 | hg0 <;>
        rcases zmod_two_eq_zero_or_one (g 1) with hg1 | hg1
      · exact ⟨hg0, hg1⟩
      · rw [hg0, hg1, zero_smul, one_smul, zero_add] at hsum; exact False.elim (hu hsum)
      · rw [hg0, hg1, one_smul, zero_smul, add_zero] at hsum; exact False.elim (ha hsum)
      · rw [hg0, hg1, one_smul, one_smul] at hsum
        exact False.elim (hua (zmod_two_add_eq_zero_iff.mp hsum).symm)
    fin_cases i
    · exact hg01.1
    · exact hg01.2
  have hrange : Set.range ![a, u] = ({a, u} : Set V) := by ext x; simp [or_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma zmod_two_sum_span_pair {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] [AddCommMonoid W] {a u : V} (ha : a ≠ 0) (hu : u ≠ 0) (hua : u ≠ a)
    (x₀ : V) (f : V → W) :
    ∑ v ∈ (Set.toFinite (Submodule.span (ZMod 2) ({a, u} : Set V) : Set V)).toFinset,
        f (x₀ + v) =
      (f (x₀ + a) + f x₀) + (f (x₀ + u + a) + f (x₀ + u)) := by
  classical
  have hau0 : a + u ≠ 0 := fun h ↦ hua (zmod_two_add_eq_zero_iff.mp h).symm
  have haua : a + u ≠ a := fun h ↦ hu (add_left_cancel (h.trans (add_zero a).symm))
  have hauu : a + u ≠ u := fun h ↦ ha (add_right_cancel (h.trans (zero_add u).symm))
  have hset : (Set.toFinite (Submodule.span (ZMod 2) ({a, u} : Set V) : Set V)).toFinset =
      ({0, a, u, a + u} : Finset V) := by
    ext v; simp [zmod_two_span_pair_mem]
  rw [hset, sum_insert (by simp [ha.symm, hu.symm, hau0.symm]),
    sum_insert (by simp [hua.symm, haua.symm]), sum_pair hauu.symm]
  simp only [add_zero, show x₀ + (a + u) = x₀ + u + a by abel]
  abel

private lemma zmod_two_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (m : M) :
    m + m = 0 := by
  calc m + m = (1 : ZMod 2) • m + (1 : ZMod 2) • m := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • m := (add_smul 1 1 m).symm
    _ = 0 := by rw [show ((1 : ZMod 2) + 1) = 0 by decide, zero_smul]

private lemma isAPN_iff_card_filter_add_le_zmod_two {V W : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] [Nontrivial V] [AddCommGroup W] [Module (ZMod 2) W]
    [DecidableEq W] {f : V → W} :
    Function.IsAPN f ↔
      ∀ a : V, a ≠ 0 → ∀ b : W, #(Finset.univ.filter fun x ↦ f (x + a) + f x = b) ≤ 2 := by
  rw [Function.isAPN_iff_forall_diffTableCount_le_two zmod_two_add_self zmod_two_add_self]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ forall_congr' fun b ↦ ?_
  rw [Function.diffTableCount_eq_card_filter]
  simp_rw [Function.addDeriv_eq_add zmod_two_add_self f a]

/-- Over `ZMod 2`, a map $f : V \to W$ from a nontrivial finite `ZMod 2`-vector space $V$ into a
`ZMod 2`-vector space $W$ is $2$-nd order sum-free if and only if $f$ is almost perfect nonlinear
(`Function.IsAPN`). -/
theorem isSumFree_zmod_two_two_iff_isAPN {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] [Nontrivial V] [AddCommGroup W] [Module (ZMod 2) W] {f : V → W} :
    IsSumFree (ZMod 2) 2 f ↔ Function.IsAPN f := by
  classical
  let _ := Fintype.ofFinite V
  rw [isSumFree_iff_forall_submodule, isAPN_iff_card_filter_add_le_zmod_two]
  refine ⟨fun hf a ha b ↦ ?_, fun hapn x₀ E hE ↦ ?_⟩
  · by_contra! hgt
    obtain ⟨x₀, hx₀⟩ : (Finset.univ.filter fun x ↦ f (x + a) + f x = b).Nonempty :=
      card_pos.mp (by omega)
    have hnot_sub :
        ¬ (Finset.univ.filter fun x ↦ f (x + a) + f x = b) ⊆ ({x₀, x₀ + a} : Finset V) := by
      intro hsub
      have hle := card_le_card hsub
      have h2 : #({x₀, x₀ + a} : Finset V) ≤ 2 := card_insert_le x₀ {x₀ + a}
      omega
    obtain ⟨x₁, hx₁, hx₁not⟩ := not_subset.mp hnot_sub
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁not
    rw [mem_filter] at hx₀ hx₁
    have hu0 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx₁not.1
    have hua : x₁ - x₀ ≠ a := fun h ↦ hx₁not.2 (by rw [← h, add_sub_cancel])
    have hdim := zmod_two_finrank_span_pair ha hu0 hua
    have hsum := hf x₀ (Submodule.span (ZMod 2) ({a, x₁ - x₀} : Set V)) hdim
    rw [zmod_two_sum_span_pair ha hu0 hua x₀ f, add_sub_cancel, hx₀.2, hx₁.2,
      ne_eq, zmod_two_add_eq_zero_iff] at hsum
    exact hsum rfl
  · let b := Module.finBasisOfFinrankEq (ZMod 2) E hE
    have ha0 : (b 0 : V) ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
    have hu0 : (b 1 : V) ≠ 0 := fun h ↦ b.ne_zero 1 (Subtype.ext h)
    have hua : (b 1 : V) ≠ (b 0 : V) := fun h ↦ by
      have h01 : (1 : Fin 2) = 0 := b.injective (Subtype.ext h)
      omega
    have hspan : Submodule.span (ZMod 2) ({(b 0 : V), (b 1 : V)} : Set V) = E := by
      refine Submodule.eq_of_le_of_finrank_eq ?_
        (by rw [zmod_two_finrank_span_pair ha0 hu0 hua, hE])
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact (b 0).2
      · exact (b 1).2
    have hset : (Set.toFinite (E : Set V)).toFinset =
        (Set.toFinite (Submodule.span (ZMod 2) ({(b 0 : V), (b 1 : V)} : Set V) :
          Set V)).toFinset := by
      ext u; simp [hspan]
    rw [hset, zmod_two_sum_span_pair ha0 hu0 hua x₀ f, ne_eq, zmod_two_add_eq_zero_iff]
    intro heq
    set w : W := f (x₀ + b 0) + f x₀
    have ha_self : (x₀ + b 0) + b 0 = x₀ := by
      rw [add_assoc, (zmod_two_add_eq_zero_iff (x := (b 0 : V)) (y := (b 0 : V))).mpr rfl, add_zero]
    have hsub : ({x₀, x₀ + b 0, x₀ + b 1} : Finset V) ⊆
        Finset.univ.filter fun x ↦ f (x + b 0) + f x = w := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      · rfl
      · rw [ha_self, add_comm]
      · exact heq.symm
    have hcard3 : #({x₀, x₀ + b 0, x₀ + b 1} : Finset V) = 3 := by
      have h1 : x₀ ≠ x₀ + b 0 := fun h ↦ ha0 (add_left_cancel (h.symm.trans (add_zero x₀).symm))
      have h2 : x₀ ≠ x₀ + b 1 := fun h ↦ hu0 (add_left_cancel (h.symm.trans (add_zero x₀).symm))
      have h3 : x₀ + b 0 ≠ x₀ + b 1 := fun h ↦ hua (add_left_cancel h).symm
      rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]
    have hle := (card_le_card hsub).trans (hapn (b 0) ha0 w)
    omega

/-- At top order $k = \dim_F V$, a map $f : V \to W$ is $(\dim_F V)$-th order sum-free over $F$ if
and only if $\sum_{x \in V} f(x) \neq 0$. -/
theorem isSumFree_finrank_iff {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommMonoid W] {f : V → W} :
    IsSumFree F (Module.finrank F V) f ↔ ∑ x : V, f x ≠ 0 := by
  rw [isSumFree_iff_forall_submodule]
  have htop_sum : ∀ a : V,
      ∑ u ∈ (Set.toFinite ((⊤ : Submodule F V) : Set V)).toFinset, f (a + u) =
        ∑ x : V, f x := fun a ↦ by
    have hset : (Set.toFinite ((⊤ : Submodule F V) : Set V)).toFinset = Finset.univ := by
      ext u; simp
    rw [hset]
    exact Equiv.sum_comp (Equiv.addLeft a) f
  refine ⟨fun hf ↦ htop_sum 0 ▸ hf 0 ⊤ (finrank_top F V), fun hsum a E hE ↦ ?_⟩
  have htopE : E = ⊤ := Submodule.eq_top_of_finrank_eq hE
  have hset : (Set.toFinite (E : Set V)).toFinset =
      (Set.toFinite ((⊤ : Submodule F V) : Set V)).toFinset := by
    ext u; simp [htopE]
  rw [hset, htop_sum]
  exact hsum

end LowAndTopOrders

end PaperLib.AffineSubspace

/-! ### 4. Finite-Field Power Sums and Polynomial Top-Order Criteria -/

namespace PaperLib.FiniteField

open _root_.FiniteField

section PowerSumsAndPolynomials
variable {K : Type*} [Field K] [Fintype K]

/-- Over any finite field $K$, $\sum_{x \in K} x^i = 0$ whenever $i \le |K| - 2$. -/
theorem sum_pow_of_le_card_sub_two {i : ℕ} (hi : i ≤ Fintype.card K - 2) :
    ∑ x : K, x ^ i = 0 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  exact _root_.FiniteField.sum_pow_lt_card_sub_one K i (by omega)

/-- Over any finite field $K$, $\sum_{x \in K} x^{|K| - 1} = -1$. -/
theorem sum_pow_card_sub_one_eq_neg_one : ∑ x : K, x ^ (Fintype.card K - 1) = -1 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  simpa using TauCeti.FiniteField.sum_pow_of_lt (F := K) (m := Fintype.card K - 1) (by omega)

/-- Over any finite field $K$, for $0 \le i \le |K| - 1$, $\sum_{x \in K} x^i$ equals $-1$ at
$i = |K| - 1$ and $0$ for $i \le |K| - 2$. -/
theorem sum_pow_of_le_card_sub_one {i : ℕ} (hi : i ≤ Fintype.card K - 1) :
    ∑ x : K, x ^ i = if i = Fintype.card K - 1 then -1 else 0 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  exact TauCeti.FiniteField.sum_pow_of_lt (F := K) (by omega)

/-- Over a finite field $K$ of characteristic $2$, $\sum_{x \in K} x^{|K| - 1} = 1$. -/
theorem sum_pow_char_two_card_sub_one [CharP K 2] : ∑ x : K, x ^ (Fintype.card K - 1) = 1 := by
  rw [sum_pow_card_sub_one_eq_neg_one, CharTwo.neg_eq]

/-- Over a finite field $K$ of characteristic $2$, for $0 \le i \le |K| - 1$, $\sum_{x \in K} x^i$
equals $1$ at $i = |K| - 1$ and $0$ for $i \le |K| - 2$. -/
theorem sum_pow_char_two_of_le_card_sub_one [CharP K 2] {i : ℕ} (hi : i ≤ Fintype.card K - 1) :
    ∑ x : K, x ^ i = if i = Fintype.card K - 1 then 1 else 0 := by
  rw [sum_pow_of_le_card_sub_one hi, CharTwo.neg_eq]

/-- Over a finite field $K$ of even cardinality, for $0 \le i \le |K| - 1$, $\sum_{x \in K} x^i$
equals $1$ at $i = |K| - 1$ and $0$ for $i \le |K| - 2$. -/
theorem sum_pow_of_even_card (heven : Even (Fintype.card K)) {i : ℕ}
    (hi : i ≤ Fintype.card K - 1) :
    ∑ x : K, x ^ i = if i = Fintype.card K - 1 then 1 else 0 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  obtain ⟨n, hprime, hn⟩ := _root_.FiniteField.card K p
  have hp2 : p = 2 := (Nat.Prime.even_iff hprime).mp (Nat.even_pow.mp (hn ▸ heven)).1
  subst hp2; exact sum_pow_char_two_of_le_card_sub_one hi

/-- For a polynomial $P \in K[X]$ of degree at most $|K| - 1$ over a finite field $K$,
$\sum_{x \in K} P(x) = -\mathrm{coeff}_{|K| - 1}(P)$. -/
theorem sum_eval_eq_neg_coeff_of_natDegree_le {P : K[X]} (hdeg : P.natDegree ≤ Fintype.card K - 1) :
    ∑ x : K, P.eval x = -P.coeff (Fintype.card K - 1) := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hmonic : (X ^ Fintype.card K - X : K[X]).Monic := monic_X_pow_sub (by simp [hq])
  have hlt : P.natDegree < (X ^ Fintype.card K - X : K[X]).natDegree := by
    rw [natDegree_X_pow_sub_X hq]; omega
  rw [_root_.FiniteField.sum_eval_eq_neg_coeff_modByMonic,
    (modByMonic_eq_self_iff hmonic).mpr (degree_lt_degree hlt)]

end PowerSumsAndPolynomials

end PaperLib.FiniteField

namespace PaperLib.AffineSubspace

open _root_.AffineSubspace

section PolynomialTopOrder
variable {F K : Type*} [Field F] [Field K] [Fintype K] [Algebra F K]

/-- Over a finite field extension $K / F$, evaluating an arbitrary polynomial $P \in K[X]$ is
$(\dim_F K)$-th order sum-free over $F$ if and only if the $(|K| - 1)$-st coefficient of
$P \bmod (X^{|K|} - X)$ is nonzero. -/
theorem isSumFree_finrank_eval_iff_modByMonic {P : K[X]} :
    IsSumFree F (Module.finrank F K) (fun x : K ↦ P.eval x) ↔
      (P %ₘ (X ^ Fintype.card K - X)).coeff (Fintype.card K - 1) ≠ 0 := by
  rw [isSumFree_finrank_iff, _root_.FiniteField.sum_eval_eq_neg_coeff_modByMonic, neg_ne_zero]

/-- Over a finite field extension $K / F$, a polynomial $P \in K[X]$ with
$\mathrm{natDegree}(P) \le |K| - 1$ defines a $(\dim_F K)$-th order sum-free map over $F$ if and
only if $\mathrm{coeff}_{|K| - 1}(P) \neq 0$. -/
theorem isSumFree_finrank_eval_iff_coeff_ne_zero {P : K[X]}
    (hdeg : P.natDegree ≤ Fintype.card K - 1) :
    IsSumFree F (Module.finrank F K) (fun x : K ↦ P.eval x) ↔
      P.coeff (Fintype.card K - 1) ≠ 0 := by
  rw [isSumFree_finrank_iff, PaperLib.FiniteField.sum_eval_eq_neg_coeff_of_natDegree_le hdeg,
    neg_ne_zero]

/-- Over a finite field extension $K / F$, a polynomial $P \in K[X]$ with
$\mathrm{natDegree}(P) \le |K| - 1$ defines a $(\dim_F K)$-th order sum-free map over $F$ if and
only if $\mathrm{natDegree}(P) = |K| - 1$. -/
theorem isSumFree_finrank_eval_iff_natDegree_eq {P : K[X]}
    (hdeg : P.natDegree ≤ Fintype.card K - 1) :
    IsSumFree F (Module.finrank F K) (fun x : K ↦ P.eval x) ↔
      P.natDegree = Fintype.card K - 1 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  rw [isSumFree_finrank_eval_iff_coeff_ne_zero hdeg]
  refine ⟨fun hc ↦ le_antisymm hdeg (le_natDegree_of_ne_zero hc), fun heq ↦ ?_⟩
  have hP0 : P ≠ 0 := by rintro rfl; rw [natDegree_zero] at heq; omega
  rw [← heq]
  exact leadingCoeff_ne_zero.mpr hP0

end PolynomialTopOrder

end PaperLib.AffineSubspace

/-! ### 5. Reciprocal Power Maps $g_s$ and the Multiplicative Inverse Map $f_{\mathrm{inv}}$ -/

namespace PaperLib.FiniteField

open _root_.FiniteField

section ReciprocalPowerMaps

/-- The $s$-th reciprocal power map $g_s : K \to K$ on a field $K$, sending $x \mapsto (x^s)^{-1}$
with the field-inversion convention $0^{-1} = 0$. -/
def invPowFun (K : Type*) [Field K] (s : ℕ) (x : K) : K := (x ^ s)⁻¹

/-- Definitional unfolding of `PaperLib.FiniteField.invPowFun`. -/
theorem invPowFun_def (K : Type*) [Field K] (s : ℕ) (x : K) :
    invPowFun K s x = (x ^ s)⁻¹ := by rfl

/-- The multiplicative inverse map $f_{\mathrm{inv}} : K \to K$ on a field $K$, sending
$x \mapsto x^{-1}$ with $0^{-1} = 0$. -/
def mulInvFun (K : Type*) [Field K] (x : K) : K := x⁻¹

/-- Definitional unfolding of `PaperLib.FiniteField.mulInvFun`. -/
theorem mulInvFun_def (K : Type*) [Field K] (x : K) : mulInvFun K x = x⁻¹ := by rfl

/-- For every nonzero exponent $s \neq 0$, `PaperLib.FiniteField.invPowFun K s 0 = 0`. -/
@[simp, grind =] theorem invPowFun_zero (K : Type*) [Field K] {s : ℕ} (hs : s ≠ 0) :
    invPowFun K s 0 = 0 := by rw [invPowFun_def, zero_pow hs, inv_zero]

/-- At exponent $s = 0$, `PaperLib.FiniteField.invPowFun K 0 x = 1` for every $x \in K$. -/
@[simp, grind =] theorem invPowFun_zero_left (K : Type*) [Field K] (x : K) :
    invPowFun K 0 x = 1 := by rw [invPowFun_def, pow_zero, inv_one]

/-- Evaluating `PaperLib.FiniteField.mulInvFun K` at $0$ yields $0$. -/
@[simp, grind =] theorem mulInvFun_zero (K : Type*) [Field K] : mulInvFun K 0 = 0 := inv_zero

/-- Evaluating `PaperLib.FiniteField.invPowFun K s` at $1$ yields $1$. -/
@[simp, grind =] theorem invPowFun_one_right (K : Type*) [Field K] (s : ℕ) :
    invPowFun K s 1 = 1 := by rw [invPowFun_def, one_pow, inv_one]

/-- Evaluating `PaperLib.FiniteField.mulInvFun K` at $1$ yields $1$. -/
@[simp, grind =] theorem mulInvFun_one (K : Type*) [Field K] : mulInvFun K 1 = 1 := inv_one

/-- At exponent $s = 1$, `PaperLib.FiniteField.invPowFun K 1` coincides with
`PaperLib.FiniteField.mulInvFun K`. -/
@[simp, grind =] theorem invPowFun_one_eq_mulInvFun (K : Type*) [Field K] :
    invPowFun K 1 = mulInvFun K := by ext x; rw [invPowFun_def, pow_one, mulInvFun_def]

/-- Over any field $K$, `PaperLib.FiniteField.mulInvFun K` is an involution. -/
theorem mulInvFun_involutive (K : Type*) [Field K] : Function.Involutive (mulInvFun K) :=
  inv_involutive

/-- Over any field $K$, `PaperLib.FiniteField.mulInvFun K` is bijective. -/
theorem mulInvFun_bijective (K : Type*) [Field K] : Function.Bijective (mulInvFun K) :=
  (mulInvFun_involutive K).bijective

/-- Over a finite field $K$, whenever $1 \le s$ and $s + 1 < |K|$, the reciprocal power map
`PaperLib.FiniteField.invPowFun K s` agrees everywhere on $K$ with $x \mapsto x^{|K| - 1 - s}$. -/
theorem invPowFun_eq_pow {K : Type*} [Field K] [Fintype K] {s : ℕ} (hs1 : 1 ≤ s)
    (hs2 : s + 1 < Fintype.card K) (x : K) :
    invPowFun K s x = x ^ (Fintype.card K - 1 - s) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [invPowFun_zero K (by omega), zero_pow (by omega)]
  · rw [invPowFun_def]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, show s + (Fintype.card K - 1 - s) = Fintype.card K - 1 by omega]
    exact _root_.FiniteField.pow_card_sub_one_eq_one x hx

/-- Over a finite field $K$ with $|K| > 2$, `PaperLib.FiniteField.mulInvFun K` agrees everywhere on
$K$ with $x \mapsto x^{|K| - 2}$. -/
theorem mulInvFun_eq_pow {K : Type*} [Field K] [Fintype K] (hK : 2 < Fintype.card K) (x : K) :
    mulInvFun K x = x ^ (Fintype.card K - 2) := by
  simpa [Nat.sub_sub] using invPowFun_eq_pow (K := K) (s := 1) le_rfl hK x

/-- Every field homomorphism commutes with `PaperLib.FiniteField.invPowFun`. -/
theorem map_invPowFun {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (s : ℕ) (x : K) :
    φ (invPowFun K s x) = invPowFun K' s (φ x) := by
  rw [invPowFun_def, invPowFun_def, map_inv₀, map_pow]

/-- Every field homomorphism commutes with `PaperLib.FiniteField.mulInvFun`. -/
theorem map_mulInvFun {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (x : K) :
    φ (mulInvFun K x) = mulInvFun K' (φ x) := by
  rw [mulInvFun_def, mulInvFun_def, map_inv₀]

/-- Invariance of $k$-th order sum-freedom of `PaperLib.FiniteField.invPowFun` under an $F$-algebra
isomorphism $e : E \simeq_F E'$ between finite extension fields. -/
theorem isSumFree_invPowFun_iff_of_algEquiv {F E E' : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] [Field E'] [Finite E'] [Algebra F E'] (e : E ≃ₐ[F] E') (k s : ℕ) :
    PaperLib.AffineSubspace.IsSumFree F k (invPowFun E s) ↔
      PaperLib.AffineSubspace.IsSumFree F k (invPowFun E' s) := by
  have hcomm : invPowFun E' s ∘ e.toLinearEquiv = e.toRingEquiv.toAddEquiv ∘ invPowFun E s := by
    ext x; exact (map_invPowFun e.toRingHom s x).symm
  rw [← PaperLib.AffineSubspace.isSumFree_comp_linearEquiv_iff e.toLinearEquiv, hcomm,
    PaperLib.AffineSubspace.isSumFree_comp_addEquiv_iff e.toRingEquiv.toAddEquiv]

/-- Invariance of $k$-th order sum-freedom of `PaperLib.FiniteField.mulInvFun` under an $F$-algebra
isomorphism $e : E \simeq_F E'$ between finite extension fields. -/
theorem isSumFree_mulInvFun_iff_of_algEquiv {F E E' : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] [Field E'] [Finite E'] [Algebra F E'] (e : E ≃ₐ[F] E') (k : ℕ) :
    PaperLib.AffineSubspace.IsSumFree F k (mulInvFun E) ↔
      PaperLib.AffineSubspace.IsSumFree F k (mulInvFun E') := by
  simpa using isSumFree_invPowFun_iff_of_algEquiv e k 1

end ReciprocalPowerMaps

/-! ### 6. Non-Sum-Free Order Sets and Carlet's Conjecture -/

section NonSumFreeOrdersAndConjecture

/-- For an extension of finite fields $E / F$ ($q = |F|$, $n = [E : F]$),
`PaperLib.FiniteField.nonSumFreeOrders F E` is the finite set $\mathcal{K}(E / F)$ of orders
$1 \le k \le n - 1$ for which the canonical reciprocal power map
$g_{q - 1} = \mathrm{invPowFun}\,E\,(q - 1)$ fails to be $k$-th order sum-free over $F$. -/
noncomputable def nonSumFreeOrders (F E : Type*) [Field F] [Field E] [Finite E]
    [Algebra F E] : Finset ℕ :=
  @Finset.filter ℕ
    (fun k ↦ ¬ PaperLib.AffineSubspace.IsSumFree F k (invPowFun E (Nat.card F - 1)))
    (Classical.decPred _) (Finset.Icc 1 (Module.finrank F E - 1))

/-- Definitional unfolding of `PaperLib.FiniteField.nonSumFreeOrders`. -/
theorem nonSumFreeOrders_def (F E : Type*) [Field F] [Field E] [Finite E]
    [Algebra F E] :
    nonSumFreeOrders F E =
      @Finset.filter ℕ
        (fun k ↦ ¬ PaperLib.AffineSubspace.IsSumFree F k (invPowFun E (Nat.card F - 1)))
        (Classical.decPred _) (Finset.Icc 1 (Module.finrank F E - 1)) := by rfl

/-- Membership characterization for `PaperLib.FiniteField.nonSumFreeOrders`. -/
@[simp, grind =] theorem mem_nonSumFreeOrders {F E : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] {k : ℕ} :
    k ∈ nonSumFreeOrders F E ↔
      (1 ≤ k ∧ k ≤ Module.finrank F E - 1) ∧
        ¬ PaperLib.AffineSubspace.IsSumFree F k (invPowFun E (Nat.card F - 1)) := by
  simp [nonSumFreeOrders_def]

/-- Isomorphic finite field extensions over $F$ have identical non-sum-free order sets. -/
theorem nonSumFreeOrders_congr {F E E' : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] [Field E'] [Finite E'] [Algebra F E'] (e : E ≃ₐ[F] E') :
    nonSumFreeOrders F E = nonSumFreeOrders F E' := by
  ext k
  rw [mem_nonSumFreeOrders, mem_nonSumFreeOrders, e.toLinearEquiv.finrank_eq,
    isSumFree_invPowFun_iff_of_algEquiv e]

/-- The binary non-sum-free order set $\mathcal{K}_n \subseteq \{1, \dots, n - 1\}$ for the
multiplicative inverse map $f_{\mathrm{inv}}(x) = x^{-1}$ ($0^{-1} = 0$) over $\mathbb{F}_2$:
defined on `GaloisField 2 n` over `ZMod 2` for $n > 0$ and empty at $n = 0$. -/
noncomputable def binaryNonSumFreeOrders (n : ℕ) : Finset ℕ :=
  if _ : 0 < n then nonSumFreeOrders (ZMod 2) (GaloisField 2 n) else ∅

/-- Definitional unfolding of `PaperLib.FiniteField.binaryNonSumFreeOrders`. -/
theorem binaryNonSumFreeOrders_def (n : ℕ) :
    binaryNonSumFreeOrders n =
      if _ : 0 < n then nonSumFreeOrders (ZMod 2) (GaloisField 2 n) else ∅ := by rfl

/-- Unfolding `PaperLib.FiniteField.binaryNonSumFreeOrders n` when $n > 0$. -/
theorem binaryNonSumFreeOrders_of_pos {n : ℕ} (hn : 0 < n) :
    binaryNonSumFreeOrders n = nonSumFreeOrders (ZMod 2) (GaloisField 2 n) := by
  simp [binaryNonSumFreeOrders_def, hn]

/-- At $n = 0$, `PaperLib.FiniteField.binaryNonSumFreeOrders 0 = ∅`. -/
@[simp] theorem binaryNonSumFreeOrders_zero : binaryNonSumFreeOrders 0 = ∅ := by
  simp [binaryNonSumFreeOrders_def]

/-- Membership characterization for `PaperLib.FiniteField.binaryNonSumFreeOrders`. -/
@[simp, grind =] theorem mem_binaryNonSumFreeOrders {n k : ℕ} :
    k ∈ binaryNonSumFreeOrders n ↔
      (1 ≤ k ∧ k ≤ n - 1) ∧
        ¬ PaperLib.AffineSubspace.IsSumFree (ZMod 2) k (mulInvFun (GaloisField 2 n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [binaryNonSumFreeOrders_zero, notMem_empty, false_iff, not_and]; omega
  · rw [binaryNonSumFreeOrders_of_pos hn, mem_nonSumFreeOrders,
      GaloisField.finrank 2 hn.ne', Nat.card_zmod]
    simp

/-- At $n = 1$, `PaperLib.FiniteField.binaryNonSumFreeOrders 1 = ∅`. -/
@[simp] theorem binaryNonSumFreeOrders_one : binaryNonSumFreeOrders 1 = ∅ := by
  ext k; simp only [mem_binaryNonSumFreeOrders, notMem_empty, iff_false, not_and]; omega

/-- Canonical binary transfer theorem: for every finite field $E$ over `ZMod 2`, its non-sum-free
order set `PaperLib.FiniteField.nonSumFreeOrders (ZMod 2) E` equals
`PaperLib.FiniteField.binaryNonSumFreeOrders (Module.finrank (ZMod 2) E)`. -/
theorem nonSumFreeOrders_zmod_two_eq (E : Type*) [Field E] [Finite E] [Algebra (ZMod 2) E] :
    nonSumFreeOrders (ZMod 2) E = binaryNonSumFreeOrders (Module.finrank (ZMod 2) E) := by
  have hcard : Nat.card E = 2 ^ Module.finrank (ZMod 2) E := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hn : 0 < Module.finrank (ZMod 2) E := by
    have hq : 1 < Nat.card E := Finite.one_lt_card
    rcases Nat.eq_zero_or_pos (Module.finrank (ZMod 2) E) with h0 | hpos
    · rw [h0, pow_zero] at hcard; omega
    · exact hpos
  rw [binaryNonSumFreeOrders_of_pos hn]
  exact nonSumFreeOrders_congr
    (GaloisField.algEquivGaloisField 2 (Module.finrank (ZMod 2) E) hcard)

/-- Order $1$ never belongs to `PaperLib.FiniteField.binaryNonSumFreeOrders n`, because
$f_{\mathrm{inv}}$ is always a bijection on `GaloisField 2 n`. -/
theorem one_notMem_binaryNonSumFreeOrders (n : ℕ) : 1 ∉ binaryNonSumFreeOrders n := by
  rw [mem_binaryNonSumFreeOrders]; rintro ⟨_, hnot⟩; apply hnot
  exact PaperLib.AffineSubspace.isSumFree_zmod_two_one_iff_injective.mpr
    (mulInvFun_bijective (GaloisField 2 n)).1

/-- At $n = 2$, `PaperLib.FiniteField.binaryNonSumFreeOrders 2 = ∅`. -/
@[simp] theorem binaryNonSumFreeOrders_two : binaryNonSumFreeOrders 2 = ∅ := by
  ext k; simp only [notMem_empty, iff_false]; intro hk
  have hk1 : k = 1 := by have hb := (mem_binaryNonSumFreeOrders.mp hk).1; omega
  rw [hk1] at hk; exact one_notMem_binaryNonSumFreeOrders 2 hk

/-- Positive benchmark on `GaloisField 2 2`: `PaperLib.FiniteField.mulInvFun (GaloisField 2 2)` is
$1$-st order sum-free over `ZMod 2`. -/
theorem isSumFree_one_mulInvFun_galoisField_two_two :
    PaperLib.AffineSubspace.IsSumFree (ZMod 2) 1 (mulInvFun (GaloisField 2 2)) :=
  PaperLib.AffineSubspace.isSumFree_zmod_two_one_self_iff_bijective.mpr
    (mulInvFun_bijective (GaloisField 2 2))

/-- Negative benchmark on `GaloisField 2 2`: `PaperLib.FiniteField.mulInvFun (GaloisField 2 2)` is
not $0$-th order sum-free over `ZMod 2` because $f_{\mathrm{inv}}(0) = 0$. -/
theorem not_isSumFree_zero_mulInvFun_galoisField_two_two :
    ¬ PaperLib.AffineSubspace.IsSumFree (ZMod 2) 0 (mulInvFun (GaloisField 2 2)) := by
  rw [PaperLib.AffineSubspace.isSumFree_zero_iff]
  exact fun h ↦ h 0 (mulInvFun_zero (GaloisField 2 2))

private lemma card_galoisField_two_two : Nat.card (GaloisField 2 2) = 4 := by
  rw [GaloisField.card 2 2 two_ne_zero]; norm_num

/-- Negative benchmark on `GaloisField 2 2`: `PaperLib.FiniteField.mulInvFun (GaloisField 2 2)` is
not $2$-nd order sum-free over `ZMod 2` because $f_{\mathrm{inv}}(x) = x^2$ has degree
$2 < 4 - 1$. -/
theorem not_isSumFree_two_mulInvFun_galoisField_two_two :
    ¬ PaperLib.AffineSubspace.IsSumFree (ZMod 2) 2 (mulInvFun (GaloisField 2 2)) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hc : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact card_galoisField_two_two
  have hfn : mulInvFun (GaloisField 2 2) = fun x ↦ (X ^ 2 : (GaloisField 2 2)[X]).eval x := by
    ext x; rw [eval_pow, eval_X, mulInvFun_eq_pow (by omega), hc]
  have hdeg : (X ^ 2 : (GaloisField 2 2)[X]).natDegree ≤ Fintype.card (GaloisField 2 2) - 1 := by
    rw [natDegree_X_pow, hc]; omega
  have htop := PaperLib.AffineSubspace.isSumFree_finrank_eval_iff_natDegree_eq (F := ZMod 2) hdeg
  rw [GaloisField.finrank 2 two_ne_zero, natDegree_X_pow, hc] at htop; rw [hfn, htop]; omega

/-- Negative benchmark on `GaloisField 2 2`: `PaperLib.FiniteField.mulInvFun (GaloisField 2 2)` is
not APN. -/
theorem not_isAPN_mulInvFun_galoisField_two_two :
    ¬ Function.IsAPN (mulInvFun (GaloisField 2 2)) := by
  rw [← PaperLib.AffineSubspace.isSumFree_zmod_two_two_iff_isAPN]
  exact not_isSumFree_two_mulInvFun_galoisField_two_two

/-- Positive benchmark on `GaloisField 2 2`: the cube map $x \mapsto x^3$ is $2$-nd order sum-free
over `ZMod 2`. -/
theorem isSumFree_two_cube_galoisField_two_two :
    PaperLib.AffineSubspace.IsSumFree (ZMod 2) 2 (fun x : GaloisField 2 2 ↦ x ^ 3) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hc : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact card_galoisField_two_two
  have hfn : (fun x : GaloisField 2 2 ↦ x ^ 3) =
      fun x ↦ (X ^ 3 : (GaloisField 2 2)[X]).eval x := by ext x; simp
  have hdeg : (X ^ 3 : (GaloisField 2 2)[X]).natDegree ≤ Fintype.card (GaloisField 2 2) - 1 := by
    rw [natDegree_X_pow, hc]
  have htop := PaperLib.AffineSubspace.isSumFree_finrank_eval_iff_natDegree_eq (F := ZMod 2) hdeg
  rw [GaloisField.finrank 2 two_ne_zero, natDegree_X_pow, hc] at htop; rw [hfn, htop]

/-- **Carlet's binary inverse sum-freedom conjecture at degree $n$**: if $n$ is odd and $n \ge 7$,
then `PaperLib.FiniteField.binaryNonSumFreeOrders n` equals $\{3, 4, \dots, n - 3\}$, meaning that
the multiplicative inverse map $f_{\mathrm{inv}}(x) = x^{-1}$ ($0^{-1} = 0$) on $\mathbb{F}_{2^n}$
fails to be $k$-th order sum-free over $\mathbb{F}_2$ for every $3 \le k \le n - 3$.

References: C. Carlet, "On the vector subspaces of $\mathbb{F}_{2^n}$ over which the multiplicative
inverse function sums to zero", *Designs, Codes and Cryptography* (2024),
doi:10.1007/s10623-024-01531-6; C. Carlet, "Two Generalizations of Almost Perfect Nonlinearity",
*Journal of Cryptology* 38 (2025), no. 2, doi:10.1007/s00145-025-09538-5; C. Carlet and X.-D. Hou,
"More on the sum-freedom of the multiplicative inverse function", *Designs, Codes and Cryptography*
(2025), doi:10.1007/s10623-025-01712-x. -/
def carletInverseSumFreeConjectureAt (n : ℕ) : Prop :=
  Odd n → 7 ≤ n → binaryNonSumFreeOrders n = Finset.Icc 3 (n - 3)

/-- Definitional unfolding of `PaperLib.FiniteField.carletInverseSumFreeConjectureAt`. -/
theorem carletInverseSumFreeConjectureAt_def (n : ℕ) :
    carletInverseSumFreeConjectureAt n =
      (Odd n → 7 ≤ n → binaryNonSumFreeOrders n = Finset.Icc 3 (n - 3)) := by rfl

/-- Equivalence characterization of `PaperLib.FiniteField.carletInverseSumFreeConjectureAt`. -/
@[grind =] theorem carletInverseSumFreeConjectureAt_iff {n : ℕ} :
    carletInverseSumFreeConjectureAt n ↔
      (Odd n → 7 ≤ n → binaryNonSumFreeOrders n = Finset.Icc 3 (n - 3)) := Iff.rfl

/-- Reformulation of `PaperLib.FiniteField.carletInverseSumFreeConjectureAt n` over any concrete
finite field $E$ over `ZMod 2` of degree $[E : \mathbb{F}_2] = n$. -/
theorem carletInverseSumFreeConjectureAt_iff_of_finrank_eq (E : Type*) [Field E] [Finite E]
    [Algebra (ZMod 2) E] {n : ℕ} (hdeg : Module.finrank (ZMod 2) E = n) :
    carletInverseSumFreeConjectureAt n ↔
      (Odd n → 7 ≤ n → nonSumFreeOrders (ZMod 2) E = Finset.Icc 3 (n - 3)) := by
  subst hdeg; rw [carletInverseSumFreeConjectureAt_iff, nonSumFreeOrders_zmod_two_eq]

/-- **Carlet's binary inverse sum-freedom conjecture**: for every odd integer $n \ge 7$, the binary
multiplicative inverse map $f_{\mathrm{inv}}(x) = x^{-1}$ ($0^{-1} = 0$) on $\mathbb{F}_{2^n}$ has
non-sum-free order set $\mathcal{K}_n = \{3, 4, \dots, n - 3\}$.

References: C. Carlet, "On the vector subspaces of $\mathbb{F}_{2^n}$ over which the multiplicative
inverse function sums to zero", *Designs, Codes and Cryptography* (2024),
doi:10.1007/s10623-024-01531-6; C. Carlet, "Two Generalizations of Almost Perfect Nonlinearity",
*Journal of Cryptology* 38 (2025), no. 2, doi:10.1007/s00145-025-09538-5; C. Carlet and X.-D. Hou,
"More on the sum-freedom of the multiplicative inverse function", *Designs, Codes and Cryptography*
(2025), doi:10.1007/s10623-025-01712-x. -/
def carletInverseSumFreeConjecture : Prop := ∀ n : ℕ, carletInverseSumFreeConjectureAt n

/-- Definitional unfolding of `PaperLib.FiniteField.carletInverseSumFreeConjecture`. -/
theorem carletInverseSumFreeConjecture_def :
    carletInverseSumFreeConjecture = ∀ n : ℕ, carletInverseSumFreeConjectureAt n := by rfl

/-- Equivalence characterization of `PaperLib.FiniteField.carletInverseSumFreeConjecture`. -/
@[grind =] theorem carletInverseSumFreeConjecture_iff :
    carletInverseSumFreeConjecture ↔ ∀ n : ℕ, carletInverseSumFreeConjectureAt n := Iff.rfl

/-- Conditional specialization of `PaperLib.FiniteField.carletInverseSumFreeConjecture` to any
finite field $E$ over `ZMod 2` of odd degree $[E : \mathbb{F}_2] \ge 7$. -/
theorem carletInverseSumFreeConjecture.nonSumFreeOrders_eq
    (hconj : carletInverseSumFreeConjecture) (E : Type*) [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hodd : Odd (Module.finrank (ZMod 2) E)) (hge : 7 ≤ Module.finrank (ZMod 2) E) :
    nonSumFreeOrders (ZMod 2) E = Finset.Icc 3 (Module.finrank (ZMod 2) E - 3) := by
  rw [nonSumFreeOrders_zmod_two_eq]; exact hconj (Module.finrank (ZMod 2) E) hodd hge

end NonSumFreeOrdersAndConjecture
end PaperLib.FiniteField
