module

public import PaperLib.FieldTheory.GaloisCohomology.Additive
public import PaperLib.RingTheory.WittVector.Truncated
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.ZMod
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension

import PaperLib.Algebra.CharP.ArtinSchreier
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Defs
import Mathlib.RingTheory.WittVector.WittPolynomial
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Data.ZMod.TrivialAction
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Explicit
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence
import TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete

/-!
# Artin–Schreier–Witt Theory, Cyclic `p^n`-Extension Duality, and Characteristic-`p` `cd_p ≤ 1`

Over a field `K` of prime characteristic `p`, the truncated Witt-vector Artin–Schreier–Witt
operator `wp_n(x) = F_n(x) - x` fits into an `AbsoluteGaloisGroup K`-equivariant short exact
sequence `0 → ZMod (p ^ n) → W_n(K^sep) → W_n(K^sep) → 0` of discrete Galois modules. Combined
with all-degree continuous additive vanishing for `W_n(K^sep)` (proved by induction on `n` via
the Verschiebung–truncation tower `0 → W_1(K^sep) → W_{n+1}(K^sep) → W_n(K^sep) → 0`), this
establishes:

1. `PaperLib.FieldTheory.BlumCasusWitt.wittArtinSchreierOp_additiveExact_frobSubId`:
   short exactness and Galois equivariance of
   `0 → ZMod (p ^ n) → W_n(K^sep) →[F_n - id] W_n(K^sep) → 0` with
   `W_n(ZMod p) ≃+* ZMod (p ^ n)`.
2. `PaperLib.FieldTheory.BlumCasusWitt.artinSchreierWitt_cyclicPn_pontryaginDual`:
   all-degree Witt additive Hilbert 90, the `ZMod (p ^ n)`-linear isomorphisms
   `W_n(K) / wp_n(W_n(K)) ≃ₗ H¹(G_K, ZMod (p ^ n)) ≃ₗ Hom_cont(G_K, ZMod (p ^ n))`,
   and the cyclic degree-`p^n` Galois extension classification.
3. `PaperLib.FieldTheory.BlumCasusWitt.charP_cohomologicalPDimension_atMostOne`:
   vanishing of `H²(G_K, ZMod (p ^ n))` for all `n : ℕ`, vanishing of
   `H^{q+2}(G_K, 𝔽_p)`, and `cd_p(G_K) ≤ 1`.
4. Explicit length-`2` Witt addition and Artin–Schreier–Witt coordinate formulas
   (`truncatedWittVector_add_coeff_one`, `artinSchreierWitt_lengthTwo_iff`,
   `truncatedWittVector_charTwo_add_coeff_one`, `artinSchreierWitt_charTwo_lengthTwo_iff`)
   together with concrete witnesses on `ZMod p` and `SeparableClosure (ZMod p)`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open CategoryTheory TauCeti TauCeti.ContCohomology
open TruncatedWittVector (frobeniusEnd verschiebungIterate lengthOneRingEquiv zmodEquivTrunc
  constantCoeff coeff_frobeniusEnd coeff_map coeff_mk coeff_truncate map_frobeniusEnd
  map_truncate map_verschiebungIterate map_injective map_comp map_id constantCoeff_apply)

namespace PaperLib.FieldTheory.BlumCasusWitt

universe u

attribute [local instance 2000] Ring.toAddCommGroup

private instance instCharPSeparableClosure {F : Type*} [Field F] (p : ℕ) [CharP F p] :
    CharP (SeparableClosure F) p :=
  charP_of_injective_algebraMap (algebraMap F (SeparableClosure F)).injective p

private theorem algEquiv_toRingHom_apply {K : Type u} [Field K]
    (g : AbsoluteGaloisGroup K) (y : SeparableClosure K) : g.toRingHom y = g y := rfl

/-! ### 1. The Artin–Schreier–Witt Operator, Cokernel, and Discrete Galois Module `W_n(K^sep)` -/

section OperatorAndQuotient

variable (R : Type*) [CommRing R] (p n : ℕ) [Fact p.Prime] [CharP R p]

/-- The truncated Artin–Schreier–Witt operator `wp_n(x) = F_n(x) - x` on
`TruncatedWittVector p n R` over a commutative ring `R` of prime characteristic `p`. -/
noncomputable def wittArtinSchreierOp :
    TruncatedWittVector p n R →+ TruncatedWittVector p n R :=
  (frobeniusEnd (p := p) (n := n) (R := R)).toAddMonoidHom -
    AddMonoidHom.id (TruncatedWittVector p n R)

/-- Definitional unfolding of `wittArtinSchreierOp` as `frobeniusEnd - id`. -/
theorem wittArtinSchreierOp_def :
    wittArtinSchreierOp R p n =
      (frobeniusEnd (p := p) (n := n) (R := R)).toAddMonoidHom -
        AddMonoidHom.id (TruncatedWittVector p n R) := by rfl

variable {R p n} in
/-- Pointwise formula `wittArtinSchreierOp R p n x = frobeniusEnd x - x`. -/
@[simp, grind =]
theorem wittArtinSchreierOp_apply (x : TruncatedWittVector p n R) :
    wittArtinSchreierOp R p n x = frobeniusEnd x - x := by rfl

variable {R p n} in
/-- Functorial pushforward `TruncatedWittVector.map f` intertwines `wittArtinSchreierOp`. -/
theorem map_wittArtinSchreierOp {S : Type*} [CommRing S] [CharP S p] (f : R →+* S)
    (x : TruncatedWittVector p n R) :
    TruncatedWittVector.map f (wittArtinSchreierOp R p n x) =
      wittArtinSchreierOp S p n (TruncatedWittVector.map f x) := by
  rw [wittArtinSchreierOp_apply, wittArtinSchreierOp_apply, map_sub, map_frobeniusEnd]

/-- The canonical prime-Witt ring embedding `ZMod (p ^ n) →+* TruncatedWittVector p n R` over a
commutative ring `R` of prime characteristic `p`. -/
noncomputable def primeWittInclusion : ZMod (p ^ n) →+* TruncatedWittVector p n R :=
  (TruncatedWittVector.map (ZMod.castHom dvd_rfl R)).comp (zmodEquivTrunc p n).toRingHom

/-- `primeWittInclusion R p n` is injective for every commutative ring `R` of characteristic `p`. -/
theorem primeWittInclusion_injective : Function.Injective (primeWittInclusion R p n) :=
  (map_injective (ZMod.castHom dvd_rfl R) (ZMod.castHom_injective R)).comp
    (zmodEquivTrunc p n).injective

private theorem natCast_pow_eq_zero_truncatedWitt :
    ((p ^ n : ℕ) : TruncatedWittVector p n R) = 0 := by
  have hchar : CharP (TruncatedWittVector p n R) (p ^ n) :=
    have := TruncatedWittVector.charP_zmod p n
    charP_of_injective_ringHom
      (map_injective (ZMod.castHom dvd_rfl R) (ZMod.castHom_injective R)) (p ^ n)
  exact @CharP.cast_eq_zero _ _ _ hchar

/-- The truncated Artin–Schreier–Witt cokernel `W_n(R) ⧸ im(wp_n)` over a characteristic-`p`
commutative ring `R`. -/
@[expose] def ArtinSchreierWittQuotient : Type _ :=
  TruncatedWittVector p n R ⧸ (wittArtinSchreierOp R p n).range

/-- Additive commutative group structure on `ArtinSchreierWittQuotient R p n`. -/
noncomputable instance ArtinSchreierWittQuotient.instAddCommGroup :
    AddCommGroup (ArtinSchreierWittQuotient R p n) :=
  QuotientAddGroup.Quotient.addCommGroup (wittArtinSchreierOp R p n).range

/-- Canonical `ZMod (p ^ n)`-module structure on `ArtinSchreierWittQuotient R p n`. -/
noncomputable instance ArtinSchreierWittQuotient.instModuleZModPow :
    Module (ZMod (p ^ n)) (ArtinSchreierWittQuotient R p n) :=
  QuotientAddGroup.zmodModule fun x ↦ by
    rw [nsmul_eq_mul, natCast_pow_eq_zero_truncatedWitt, zero_mul]; exact zero_mem _

/-- Canonical quotient homomorphism `W_n(R) →+ ArtinSchreierWittQuotient R p n`. -/
@[expose] noncomputable def artinSchreierWittQuotientMk :
    TruncatedWittVector p n R →+ ArtinSchreierWittQuotient R p n :=
  QuotientAddGroup.mk' (wittArtinSchreierOp R p n).range

/-- `artinSchreierWittQuotientMk R p n` is surjective. -/
theorem artinSchreierWittQuotientMk_surjective :
    Function.Surjective (artinSchreierWittQuotientMk R p n) :=
  QuotientAddGroup.mk'_surjective _

variable {R p n} in
/-- `artinSchreierWittQuotientMk R p n x = 0` if and only if `x = F_n(y) - y` for some `y`. -/
@[grind =]
theorem artinSchreierWittQuotientMk_eq_zero_iff (x : TruncatedWittVector p n R) :
    artinSchreierWittQuotientMk R p n x = 0 ↔
      ∃ y : TruncatedWittVector p n R, frobeniusEnd y - y = x := by
  change QuotientAddGroup.mk' (wittArtinSchreierOp R p n).range x = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  simp only [wittArtinSchreierOp_apply]

private theorem frobeniusEnd_primeWittInclusion (c : ZMod (p ^ n)) :
    frobeniusEnd (primeWittInclusion R p n c) = primeWittInclusion R p n c := by
  change frobeniusEnd (TruncatedWittVector.map (ZMod.castHom dvd_rfl R)
    (zmodEquivTrunc p n c)) = _
  rw [← map_frobeniusEnd]
  exact congrArg (TruncatedWittVector.map (ZMod.castHom dvd_rfl R)) <|
    TruncatedWittVector.ext fun i ↦ by rw [coeff_frobeniusEnd, ZMod.pow_card]; rfl

/-- Over any integral domain `R` of prime characteristic `p`, the sequence
`0 → ZMod (p ^ n) →[primeWittInclusion] W_n(R) →[wittArtinSchreierOp] W_n(R)` is exact at
`W_n(R)`. -/
theorem exact_primeWittInclusion_wittArtinSchreierOp [IsDomain R] :
    Function.Exact (primeWittInclusion R p n).toAddMonoidHom (wittArtinSchreierOp R p n) := by
  intro x; refine ⟨fun hx ↦ ?_, ?_⟩
  · have hfix : frobeniusEnd x = x := sub_eq_zero.mp hx
    have hcoord : ∀ i : Fin n, ∃ a : ZMod p, ZMod.castHom dvd_rfl R a = x.coeff i := fun i ↦ by
      have hi : x.coeff i ^ p = x.coeff i := by
        simpa only [coeff_frobeniusEnd] using congrArg (TruncatedWittVector.coeff i) hfix
      have hmem : x.coeff i ∈ TauCeti.frobeniusFixedSubring R p 1 := by
        rw [TauCeti.mem_frobeniusFixedSubring, pow_one]; exact hi
      rwa [ExpChar.frobeniusFixedSubring_one_eq_range_castHom R p] at hmem
    let w : TruncatedWittVector p n (ZMod p) := TruncatedWittVector.mk p fun i ↦ (hcoord i).choose
    refine ⟨(zmodEquivTrunc p n).symm w, ?_⟩
    change TruncatedWittVector.map (ZMod.castHom dvd_rfl R)
        (zmodEquivTrunc p n ((zmodEquivTrunc p n).symm w)) = x
    rw [RingEquiv.apply_symm_apply]
    exact TruncatedWittVector.ext fun i ↦ by rw [coeff_map, coeff_mk]; exact (hcoord i).choose_spec
  · rintro ⟨c, rfl⟩
    change frobeniusEnd (primeWittInclusion R p n c) - primeWittInclusion R p n c = 0
    rw [frobeniusEnd_primeWittInclusion, sub_self]

end OperatorAndQuotient

section Specializations

variable (p n : ℕ) [Fact p.Prime]

/-- Over `ZMod p`, `wittArtinSchreierOp (ZMod p) p n` vanishes identically. -/
@[simp, grind =]
theorem wittArtinSchreierOp_zmod_eq_zero : wittArtinSchreierOp (ZMod p) p n = 0 := by
  ext x i
  rw [wittArtinSchreierOp_apply, AddMonoidHom.zero_apply]
  have hf : frobeniusEnd x = x :=
    TruncatedWittVector.ext fun j ↦ by rw [coeff_frobeniusEnd, ZMod.pow_card]
  rw [hf, sub_self]

/-- Over `ZMod p`, `ArtinSchreierWittQuotient (ZMod p) p n` is `ZMod (p ^ n)`-linearly isomorphic
to `ZMod (p ^ n)`. -/
noncomputable def artinSchreierWittQuotientZModLinearEquiv :
    ArtinSchreierWittQuotient (ZMod p) p n ≃ₗ[ZMod (p ^ n)] ZMod (p ^ n) :=
  let toHom : ArtinSchreierWittQuotient (ZMod p) p n →+ ZMod (p ^ n) :=
    QuotientAddGroup.lift (wittArtinSchreierOp (ZMod p) p n).range
      (zmodEquivTrunc p n).symm.toAddMonoidHom
      (by rintro _ ⟨x, rfl⟩; rw [wittArtinSchreierOp_zmod_eq_zero, AddMonoidHom.zero_apply]
          exact zero_mem _)
  let invHom : ZMod (p ^ n) →+ ArtinSchreierWittQuotient (ZMod p) p n :=
    (artinSchreierWittQuotientMk (ZMod p) p n).comp (zmodEquivTrunc p n).toAddMonoidHom
  { toHom.toZModLinearMap (p ^ n) with
    invFun := invHom
    left_inv q := by
      obtain ⟨x, rfl⟩ := artinSchreierWittQuotientMk_surjective (ZMod p) p n q
      change artinSchreierWittQuotientMk (ZMod p) p n
        (zmodEquivTrunc p n ((zmodEquivTrunc p n).symm x)) = _
      rw [RingEquiv.apply_symm_apply]
    right_inv c := by
      change (zmodEquivTrunc p n).symm (zmodEquivTrunc p n c) = c
      rw [RingEquiv.symm_apply_apply] }

open Polynomial in
private theorem exists_artinSchreier_root_of_isSepClosed (L : Type*) [Field L] [IsSepClosed L]
    [CharP L p] (u : L) : ∃ θ : L, θ ^ p - θ = u := by
  have hp : p.Prime := Fact.out
  let f : L[X] := X ^ p - X - C u
  have hderiv : derivative f = -1 := by
    simp only [f, map_sub, derivative_X_pow, derivative_X, derivative_C, CharP.cast_eq_zero,
      map_zero, zero_mul, zero_sub, sub_zero]
  have hsep : f.Separable := by rw [Polynomial.Separable, hderiv]; exact ⟨0, -1, by simp⟩
  have hdeg_pos : 0 < f.degree := by
    have h1 : (X ^ p : L[X]).degree = (p : WithBot ℕ) := Polynomial.degree_X_pow p
    have h2 : (X + C u : L[X]).degree < (X ^ p : L[X]).degree := by
      rw [h1]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr hp.one_lt
      · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hp.pos)
    have hf_eq : f = X ^ p - (X + C u) := by ring
    rw [hf_eq, Polynomial.degree_sub_eq_left_of_degree_lt h2, h1]
    exact WithBot.coe_pos.mpr hp.pos
  obtain ⟨θ, hθ⟩ := IsSepClosed.exists_root f (ne_of_gt hdeg_pos) hsep
  refine ⟨θ, ?_⟩
  rw [Polynomial.IsRoot.def] at hθ
  simp only [f, eval_sub, eval_pow, eval_X, eval_C] at hθ
  exact sub_eq_zero.mp hθ

/-- Over any separably closed field `L` of prime characteristic `p`, `wittArtinSchreierOp L p n`
is surjective for every `n : ℕ`. -/
theorem wittArtinSchreierOp_surjective_of_isSepClosed (L : Type*) [Field L] [IsSepClosed L]
    [CharP L p] : Function.Surjective (wittArtinSchreierOp L p n) := by
  induction n with
  | zero => exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro y
    obtain ⟨x₀, hx₀⟩ := ih (TruncatedWittVector.truncate (Nat.le_succ n) y)
    obtain ⟨w₀, hw₀⟩ := WittVector.truncate_surjective p n L x₀
    let x₁ : TruncatedWittVector p (n + 1) L := WittVector.truncate (n + 1) w₀
    have hx₁_tr : TruncatedWittVector.truncate (Nat.le_succ n) x₁ = x₀ := by
      dsimp only [x₁]; rw [TruncatedWittVector.truncate_wittVector_truncate, hw₀]
    have hrem_tr : TruncatedWittVector.truncate (Nat.le_succ n)
        (y - wittArtinSchreierOp L p (n + 1) x₁) = 0 := by
      rw [map_sub, wittArtinSchreierOp_apply, map_sub, TruncatedWittVector.truncate_frobeniusEnd,
        hx₁_tr, ← wittArtinSchreierOp_apply, hx₀, sub_self]
    obtain ⟨z, hz⟩ :=
      (TruncatedWittVector.exact_verschiebungIterate_truncate (p := p) (n := n) (k := 1) (R := L)
        (y - wittArtinSchreierOp L p (n + 1) x₁)).mp hrem_tr
    obtain ⟨θ, hθ⟩ := exists_artinSchreier_root_of_isSepClosed p L (z.coeff 0)
    let w : TruncatedWittVector p 1 L := lengthOneRingEquiv.symm θ
    have hw : wittArtinSchreierOp L p 1 w = z := by
      apply lengthOneRingEquiv.injective
      rw [wittArtinSchreierOp_apply, map_sub, TruncatedWittVector.lengthOneRingEquiv_apply,
        coeff_frobeniusEnd, TruncatedWittVector.lengthOneRingEquiv_apply,
        TruncatedWittVector.lengthOneRingEquiv_apply]
      simpa only [w, TruncatedWittVector.coeff_lengthOneRingEquiv_symm] using hθ
    refine ⟨x₁ + verschiebungIterate n w, ?_⟩
    rw [map_add, wittArtinSchreierOp_apply (verschiebungIterate n w),
      ← TruncatedWittVector.verschiebungIterate_frobeniusEnd,
      ← (verschiebungIterate (p := p) (R := L) n).map_sub,
      ← wittArtinSchreierOp_apply, hw, hz, add_sub_cancel]

end Specializations

/-- The discrete `AbsoluteGaloisGroup K`-module of length-`n` truncated `p`-typical Witt vectors
over `SeparableClosure K`, carrying the discrete topology and coordinatewise Galois action. -/
structure WittGaloisModule (K : Type u) [Field K] (p n : ℕ) where
  /-- The underlying truncated Witt vector in `TruncatedWittVector p n (SeparableClosure K)`. -/
  val : TruncatedWittVector p n (SeparableClosure K)

/-- Extensionality for `WittGaloisModule K p n`. -/
@[ext] theorem WittGaloisModule.ext {K : Type u} [Field K] {p n : ℕ}
    {x y : WittGaloisModule K p n} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

section GaloisModule

variable (K : Type u) [Field K] (p n : ℕ) [Fact p.Prime]

/-- Discrete topology on `WittGaloisModule K p n`. -/
instance WittGaloisModule.instTopologicalSpace : TopologicalSpace (WittGaloisModule K p n) := ⊥

/-- `WittGaloisModule K p n` carries the discrete topology. -/
instance WittGaloisModule.instDiscreteTopology : DiscreteTopology (WittGaloisModule K p n) := ⟨rfl⟩

/-- At length `0`, `WittGaloisModule K p 0` is a subsingleton. -/
instance WittGaloisModule.instSubsingletonZero : Subsingleton (WittGaloisModule K p 0) :=
  ⟨fun _ _ ↦ WittGaloisModule.ext (Subsingleton.elim _ _)⟩

/-- Additive commutative group structure on `WittGaloisModule K p n`, transferred from
`TruncatedWittVector p n (SeparableClosure K)`. -/
noncomputable instance WittGaloisModule.instAddCommGroup :
    AddCommGroup (WittGaloisModule K p n) :=
  let _ : Zero (WittGaloisModule K p n) := ⟨⟨0⟩⟩
  let _ : Add (WittGaloisModule K p n) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  let _ : Neg (WittGaloisModule K p n) := ⟨fun x ↦ ⟨-x.val⟩⟩
  let _ : Sub (WittGaloisModule K p n) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  let _ : SMul ℕ (WittGaloisModule K p n) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
  let _ : SMul ℤ (WittGaloisModule K p n) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
  Function.Injective.addCommGroup WittGaloisModule.val
    (fun _ _ h ↦ WittGaloisModule.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable {K p n} in
@[simp, grind =] theorem WittGaloisModule.val_zero : (0 : WittGaloisModule K p n).val = 0 := by rfl

variable {K p n} in
@[simp, grind =] theorem WittGaloisModule.val_add (x y : WittGaloisModule K p n) :
    (x + y).val = x.val + y.val := by rfl

variable {K p n} in
@[simp, grind =] theorem WittGaloisModule.val_neg (x : WittGaloisModule K p n) :
    (-x).val = -x.val := by rfl

variable {K p n} in
@[simp, grind =] theorem WittGaloisModule.val_sub (x y : WittGaloisModule K p n) :
    (x - y).val = x.val - y.val := by rfl

/-- Canonical additive isomorphism between `WittGaloisModule K p n` and
`TruncatedWittVector p n (SeparableClosure K)`. -/
noncomputable def WittGaloisModule.equivTruncatedWitt :
    WittGaloisModule K p n ≃+ TruncatedWittVector p n (SeparableClosure K) where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {K p n} in
@[simp, grind =] theorem WittGaloisModule.equivTruncatedWitt_apply (x : WittGaloisModule K p n) :
    WittGaloisModule.equivTruncatedWitt K p n x = x.val := by rfl

variable {K p n} in
@[simp, grind =] theorem WittGaloisModule.equivTruncatedWitt_symm_apply
    (v : TruncatedWittVector p n (SeparableClosure K)) :
    (WittGaloisModule.equivTruncatedWitt K p n).symm v = ⟨v⟩ := by rfl

/-- Coordinatewise Galois action of `AbsoluteGaloisGroup K` on `WittGaloisModule K p n`. -/
noncomputable instance WittGaloisModule.instDistribMulAction :
    DistribMulAction (AbsoluteGaloisGroup K) (WittGaloisModule K p n) where
  smul g x := ⟨TruncatedWittVector.map g.toRingHom x.val⟩
  one_smul x := WittGaloisModule.ext <| by
    change TruncatedWittVector.map (RingHom.id (SeparableClosure K)) x.val = x.val
    rw [map_id, RingHom.id_apply]
  mul_smul g h x := WittGaloisModule.ext <| by
    change TruncatedWittVector.map (g.toRingHom.comp h.toRingHom) x.val =
      TruncatedWittVector.map g.toRingHom (TruncatedWittVector.map h.toRingHom x.val)
    rw [← map_comp, RingHom.comp_apply]
  smul_zero g := WittGaloisModule.ext (map_zero _)
  smul_add g x y := WittGaloisModule.ext (map_add _ _ _)

variable {K p n} in
@[simp, grind =] theorem WittGaloisModule.val_smul (g : AbsoluteGaloisGroup K)
    (x : WittGaloisModule K p n) :
    (g • x).val = TruncatedWittVector.map g.toRingHom x.val := by rfl

private theorem isOpen_stabilizer_wittGaloisModule (x : WittGaloisModule K p n) :
    IsOpen {g : AbsoluteGaloisGroup K | g • x = x} := by
  have heq : {g : AbsoluteGaloisGroup K | g • x = x} =
      ⋂ i : Fin n, {g : AbsoluteGaloisGroup K | g (x.val.coeff i) = x.val.coeff i} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, WittGaloisModule.ext_iff,
      WittGaloisModule.val_smul, TruncatedWittVector.ext_iff, coeff_map, algEquiv_toRingHom_apply]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (IsIntegral.isLocallyConstant_apply (Algebra.IsIntegral.isIntegral _)).isOpen_fiber _

/-- The coordinatewise Galois action of `AbsoluteGaloisGroup K` on `WittGaloisModule K p n` is
continuous for the Krull topology and discrete topology on `WittGaloisModule K p n`. -/
instance WittGaloisModule.instContinuousSMul :
    ContinuousSMul (AbsoluteGaloisGroup K) (WittGaloisModule K p n) := by
  constructor; rw [continuous_prod_of_discrete_right]; intro x
  rw [continuous_discrete_rng]; intro y
  by_cases hy : ∃ g₀ : AbsoluteGaloisGroup K, g₀ • x = y
  · obtain ⟨g₀, rfl⟩ := hy
    have hpre : (fun g : AbsoluteGaloisGroup K ↦ g • x) ⁻¹' {g₀ • x} =
        (fun g : AbsoluteGaloisGroup K ↦ g₀⁻¹ * g) ⁻¹'
          {h : AbsoluteGaloisGroup K | h • x = x} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, mul_smul,
        inv_smul_eq_iff]
    rw [hpre]
    exact (isOpen_stabilizer_wittGaloisModule K p n x).preimage
      (continuous_const.mul continuous_id)
  · have hemp : (fun g : AbsoluteGaloisGroup K ↦ g • x) ⁻¹' {y} = ∅ := by
      ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hg ↦ hy ⟨g, hg⟩
    rw [hemp]; exact isOpen_empty

/-- Equivariant prime-Witt inclusion `ZMod (p ^ n) →+ WittGaloisModule K p n`. -/
noncomputable def wittPrimeIncl [CharP K p] : ZMod (p ^ n) →+ WittGaloisModule K p n :=
  (WittGaloisModule.equivTruncatedWitt K p n).symm.toAddMonoidHom.comp
    (primeWittInclusion (SeparableClosure K) p n).toAddMonoidHom

/-- Evaluation of `wittPrimeIncl` on `c : ZMod (p ^ n)`. -/
theorem val_wittPrimeIncl [CharP K p] (c : ZMod (p ^ n)) :
    let _ : CharP (SeparableClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
    (wittPrimeIncl K p n c).val = primeWittInclusion (SeparableClosure K) p n c := by rfl

/-- Every image of `wittPrimeIncl K p n` is fixed by `AbsoluteGaloisGroup K`. -/
@[simp, grind =]
theorem smul_wittPrimeIncl [CharP K p] (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)) :
    g • wittPrimeIncl K p n c = wittPrimeIncl K p n c := by
  apply WittGaloisModule.ext
  change TruncatedWittVector.map g.toRingHom
      (TruncatedWittVector.map (ZMod.castHom dvd_rfl (SeparableClosure K))
        (zmodEquivTrunc p n c)) = _
  rw [← RingHom.comp_apply (TruncatedWittVector.map g.toRingHom), map_comp]
  have hcomp : g.toRingHom.comp (ZMod.castHom dvd_rfl (SeparableClosure K)) =
      ZMod.castHom dvd_rfl (SeparableClosure K) := Subsingleton.elim _ _
  rw [hcomp]; rfl

/-- `wittPrimeIncl K p n` is equivariant for any trivial `AbsoluteGaloisGroup K`-action on
`ZMod (p ^ n)`. -/
theorem wittPrimeIncl_equivariant [CharP K p]
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod (p ^ n))]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)), g • c = c)
    (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)) :
    wittPrimeIncl K p n (g • c) = g • wittPrimeIncl K p n c := by
  rw [htriv, smul_wittPrimeIncl]

/-- `wittPrimeIncl K p n` is injective. -/
theorem wittPrimeIncl_injective [CharP K p] : Function.Injective (wittPrimeIncl K p n) :=
  (WittGaloisModule.equivTruncatedWitt K p n).symm.injective.comp
    (primeWittInclusion_injective (SeparableClosure K) p n)

/-- Equivariant Artin–Schreier–Witt endomorphism on `WittGaloisModule K p n`. -/
noncomputable def wittArtinSchreierSepEnd [CharP K p] :
    WittGaloisModule K p n →+ WittGaloisModule K p n :=
  (WittGaloisModule.equivTruncatedWitt K p n).symm.toAddMonoidHom.comp
    ((wittArtinSchreierOp (SeparableClosure K) p n).comp
      (WittGaloisModule.equivTruncatedWitt K p n).toAddMonoidHom)

/-- Evaluation of `wittArtinSchreierSepEnd` on underlying truncated Witt vectors. -/
theorem val_wittArtinSchreierSepEnd [CharP K p] (x : WittGaloisModule K p n) :
    let _ : CharP (SeparableClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
    (wittArtinSchreierSepEnd K p n x).val =
      wittArtinSchreierOp (SeparableClosure K) p n x.val := by rfl

/-- `wittArtinSchreierSepEnd K p n` commutes with the Galois action of `AbsoluteGaloisGroup K`. -/
@[simp, grind =]
theorem wittArtinSchreierSepEnd_equivariant [CharP K p]
    (g : AbsoluteGaloisGroup K) (x : WittGaloisModule K p n) :
    wittArtinSchreierSepEnd K p n (g • x) = g • wittArtinSchreierSepEnd K p n x := by
  apply WittGaloisModule.ext
  change wittArtinSchreierOp (SeparableClosure K) p n (TruncatedWittVector.map g.toRingHom x.val) =
    TruncatedWittVector.map g.toRingHom (wittArtinSchreierOp (SeparableClosure K) p n x.val)
  rw [map_wittArtinSchreierOp]

/-- `wittArtinSchreierSepEnd K p n` is surjective because `SeparableClosure K` is separably
closed. -/
theorem wittArtinSchreierSepEnd_surjective [CharP K p] :
    Function.Surjective (wittArtinSchreierSepEnd K p n) := fun y ↦ by
  obtain ⟨v, hv⟩ := wittArtinSchreierOp_surjective_of_isSepClosed p n (SeparableClosure K) y.val
  exact ⟨⟨v⟩, WittGaloisModule.ext hv⟩

/-- Exactness in the middle of `0 → ZMod (p ^ n) → WittGaloisModule K p n → WittGaloisModule K p n
→ 0`. -/
theorem wittArtinSchreierSequence_exact [CharP K p] :
    Function.Exact (wittPrimeIncl K p n) (wittArtinSchreierSepEnd K p n) := fun x ↦ by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ :=
      (exact_primeWittInclusion_wittArtinSchreierOp (SeparableClosure K) p n x.val).mp
        (congrArg WittGaloisModule.val hx)
    exact ⟨c, WittGaloisModule.ext hc⟩
  · rintro ⟨c, rfl⟩
    exact WittGaloisModule.ext
      ((exact_primeWittInclusion_wittArtinSchreierOp (SeparableClosure K) p n _).mpr ⟨c, rfl⟩)

/-- **The truncated Artin–Schreier–Witt short exact sequence**
`0 → ZMod (p ^ n) → W_n(K^sep) → W_n(K^sep) → 0` of discrete `AbsoluteGaloisGroup K`-modules, for
any trivial `AbsoluteGaloisGroup K`-action on `ZMod (p ^ n)`. -/
noncomputable def wittArtinSchreierShortExact [CharP K p]
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod (p ^ n))]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)), g • c = c) :
    DiscreteShortExact (AbsoluteGaloisGroup K) (ZMod (p ^ n))
      (WittGaloisModule K p n) (WittGaloisModule K p n) where
  incl := wittPrimeIncl K p n
  proj := wittArtinSchreierSepEnd K p n
  incl_equivariant := wittPrimeIncl_equivariant K p n htriv
  proj_equivariant := wittArtinSchreierSepEnd_equivariant K p n
  incl_injective := wittPrimeIncl_injective K p n
  proj_surjective := wittArtinSchreierSepEnd_surjective K p n
  exact := wittArtinSchreierSequence_exact K p n

@[simp] theorem wittArtinSchreierShortExact_incl [CharP K p]
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod (p ^ n))]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)), g • c = c) :
    (wittArtinSchreierShortExact K p n htriv).incl = wittPrimeIncl K p n := by rfl

@[simp] theorem wittArtinSchreierShortExact_proj [CharP K p]
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod (p ^ n))]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)), g • c = c) :
    (wittArtinSchreierShortExact K p n htriv).proj = wittArtinSchreierSepEnd K p n := by rfl

/-- **Exactness and Galois equivariance of the truncated Artin–Schreier–Witt sequence**:
over any field `K` of prime characteristic `p` and for every `n : ℕ`, the sequence
`0 → ZMod (p ^ n) → W_n(K^sep) →[F_n - id] W_n(K^sep) → 0` is short exact and
`AbsoluteGaloisGroup K`-equivariant, with `W_n(ZMod p) ≃+* ZMod (p ^ n)`. -/
theorem wittArtinSchreierOp_additiveExact_frobSubId [CharP K p] :
    let _ : CharP (SeparableClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
    Function.Injective (primeWittInclusion (SeparableClosure K) p n) ∧
      Function.Exact (primeWittInclusion (SeparableClosure K) p n).toAddMonoidHom
        (wittArtinSchreierOp (SeparableClosure K) p n) ∧
      Function.Surjective (wittArtinSchreierOp (SeparableClosure K) p n) ∧
      Nonempty (TruncatedWittVector p n (ZMod p) ≃+* ZMod (p ^ n)) ∧
      (∀ (g : AbsoluteGaloisGroup K) (x : WittGaloisModule K p n),
        wittArtinSchreierSepEnd K p n (g • x) = g • wittArtinSchreierSepEnd K p n x) ∧
      (∀ (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)),
        g • wittPrimeIncl K p n c = wittPrimeIncl K p n c) :=
  ⟨primeWittInclusion_injective (SeparableClosure K) p n,
   exact_primeWittInclusion_wittArtinSchreierOp (SeparableClosure K) p n,
   wittArtinSchreierOp_surjective_of_isSepClosed p n (SeparableClosure K),
   ⟨(zmodEquivTrunc p n).symm⟩,
   wittArtinSchreierSepEnd_equivariant K p n,
   smul_wittPrimeIncl K p n⟩

end GaloisModule

/-! ### 2. Additive Hilbert 90 for Truncated Witt Vectors, Invariants, and Pontryagin Duality -/

section AdditiveHilbert90

variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]

/-- Equivariant additive isomorphism `W_1(K^sep) ≃+ ForcedDiscrete (SeparableClosure K)`. -/
noncomputable def wittGaloisModuleOneEquiv :
    WittGaloisModule K p 1 ≃+ ForcedDiscrete (SeparableClosure K) :=
  ((WittGaloisModule.equivTruncatedWitt K p 1).trans lengthOneRingEquiv.toAddEquiv).trans
    (ForcedDiscrete.addEquiv (SeparableClosure K))

private theorem wittGaloisModuleOneEquiv_equivariant (g : AbsoluteGaloisGroup K)
    (x : WittGaloisModule K p 1) :
    wittGaloisModuleOneEquiv K p (g • x) = g • wittGaloisModuleOneEquiv K p x := by
  change ForcedDiscrete.addEquiv (SeparableClosure K)
      ((TruncatedWittVector.map g.toRingHom x.val).coeff 0) =
    g • ForcedDiscrete.addEquiv (SeparableClosure K) (x.val.coeff 0)
  rw [ForcedDiscrete.smul_addEquiv, coeff_map, algEquiv_toRingHom_apply, AlgEquiv.smul_def]

private noncomputable def wittTowerShortExact (n : ℕ) :
    DiscreteShortExact (AbsoluteGaloisGroup K) (WittGaloisModule K p 1)
      (WittGaloisModule K p (n + 1)) (WittGaloisModule K p n) where
  incl := (WittGaloisModule.equivTruncatedWitt K p (n + 1)).symm.toAddMonoidHom.comp
    ((verschiebungIterate n).comp (WittGaloisModule.equivTruncatedWitt K p 1).toAddMonoidHom)
  proj := (WittGaloisModule.equivTruncatedWitt K p n).symm.toAddMonoidHom.comp
    ((TruncatedWittVector.truncate (Nat.le_succ n)).toAddMonoidHom.comp
      (WittGaloisModule.equivTruncatedWitt K p (n + 1)).toAddMonoidHom)
  incl_equivariant g x := WittGaloisModule.ext <| by
    change verschiebungIterate n (TruncatedWittVector.map g.toRingHom x.val) =
      TruncatedWittVector.map g.toRingHom (verschiebungIterate n x.val)
    rw [map_verschiebungIterate]
  proj_equivariant g x := WittGaloisModule.ext <| by
    change TruncatedWittVector.truncate (Nat.le_succ n)
        (TruncatedWittVector.map g.toRingHom x.val) =
      TruncatedWittVector.map g.toRingHom (TruncatedWittVector.truncate (Nat.le_succ n) x.val)
    rw [map_truncate]
  incl_injective :=
    (WittGaloisModule.equivTruncatedWitt K p (n + 1)).symm.injective.comp
      ((TruncatedWittVector.verschiebungIterate_injective n).comp
        (WittGaloisModule.equivTruncatedWitt K p 1).injective)
  proj_surjective y := by
    obtain ⟨w, hw⟩ := WittVector.truncate_surjective p n (SeparableClosure K) y.val
    refine ⟨⟨WittVector.truncate (n + 1) w⟩, WittGaloisModule.ext ?_⟩
    change TruncatedWittVector.truncate (Nat.le_succ n) (WittVector.truncate (n + 1) w) = y.val
    rw [TruncatedWittVector.truncate_wittVector_truncate, hw]
  exact x := by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ :=
        (TruncatedWittVector.exact_verschiebungIterate_truncate (p := p) (n := n) (k := 1)
          (R := SeparableClosure K) x.val).mp (congrArg WittGaloisModule.val hx)
      exact ⟨⟨y⟩, WittGaloisModule.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact WittGaloisModule.ext
        ((TruncatedWittVector.exact_verschiebungIterate_truncate (p := p) (n := n) (k := 1)
          (R := SeparableClosure K) _).mpr ⟨y.val, rfl⟩)

/-- **All-degree continuous additive Hilbert's Theorem 90 for truncated Witt vectors**:
for every `n : ℕ` and every `q : ℕ`, `H^{q+1}_cont(G_K, W_n(K^sep)) = 0`. -/
theorem subsingleton_continuousCohomology_succ_wittGaloisModule (n q : ℕ) :
    Subsingleton (continuousCohomology (q + 1)
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (WittGaloisModule K p n))) := by
  have h1 : Subsingleton (continuousCohomology (q + 1)
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (WittGaloisModule K p 1))) :=
    ContinuousCohomology.subsingleton_continuousCohomology_of_iso
      (ofDiscreteModuleIso (R := ℤ) (G := AbsoluteGaloisGroup K)
        (wittGaloisModuleOneEquiv K p).toIntLinearEquiv
        (wittGaloisModuleOneEquiv_equivariant K p)) (q + 1)
  induction n with
  | zero =>
    exact ContinuousCohomology.subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton
      (WittGaloisModule K p 0) (q + 1)
  | succ n ih =>
    have : LocallyCompactSpace (AbsoluteGaloisGroup K) := locallyCompactSpace_gal K _
    have hex := (wittTowerShortExact K p n).longExact_exact₂ (q + 1)
    refine ⟨fun x y ↦ ?_⟩
    have hzero : ∀ z : continuousCohomology (q + 1)
        (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (WittGaloisModule K p (n + 1))), z = 0 := by
      intro z
      obtain ⟨a, rfl⟩ := (hex z).mp (@Subsingleton.elim _ ih _ _)
      rw [@Subsingleton.elim _ h1 a 0, map_zero]
    rw [hzero x, hzero y]

/-- Explicit `H¹(G_K, W_n(K^sep))` vanishes for every `n : ℕ`. -/
theorem subsingleton_H1_wittGaloisModule (n : ℕ) :
    Subsingleton (H1 (AbsoluteGaloisGroup K) (WittGaloisModule K p n)) := by
  have := subsingleton_continuousCohomology_succ_wittGaloisModule K p n 0
  exact (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
    (WittGaloisModule K p n)).toEquiv.subsingleton

/-- Explicit `H²(G_K, W_n(K^sep))` vanishes for every `n : ℕ`. -/
theorem subsingleton_H2_wittGaloisModule (n : ℕ) :
    Subsingleton (H2 (AbsoluteGaloisGroup K) (WittGaloisModule K p n)) := by
  have : LocallyCompactSpace (AbsoluteGaloisGroup K) := locallyCompactSpace_gal K _
  have := subsingleton_continuousCohomology_succ_wittGaloisModule K p n 1
  exact (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
    (WittGaloisModule K p n)).toEquiv.subsingleton

end AdditiveHilbert90

section InvariantsAndDuality

variable (K : Type u) [Field K] (p n : ℕ) [Fact p.Prime]

/-- An element of `WittGaloisModule K p n` is fixed by `AbsoluteGaloisGroup K` if and only if it
lies in the image of `TruncatedWittVector.map (algebraMap K (SeparableClosure K))`. -/
theorem mem_H0_wittGaloisModule_iff {x : WittGaloisModule K p n} :
    x ∈ H0 (AbsoluteGaloisGroup K) (WittGaloisModule K p n) ↔
      ∃ a : TruncatedWittVector p n K,
        (⟨TruncatedWittVector.map (algebraMap K (SeparableClosure K)) a⟩ :
          WittGaloisModule K p n) = x := by
  rw [FixedPoints.mem_addSubgroup]
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ σ ↦ ?_⟩
  · have hcoord : ∀ i : Fin n, ∃ c : K, algebraMap K (SeparableClosure K) c = x.val.coeff i := by
      intro i
      refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (x.val.coeff i)).2 fun σ ↦ ?_
      simpa only [WittGaloisModule.val_smul, coeff_map, algEquiv_toRingHom_apply] using
        congrArg (fun z : WittGaloisModule K p n ↦ z.val.coeff i) (hx σ)
    refine ⟨TruncatedWittVector.mk p fun i ↦ (hcoord i).choose,
      WittGaloisModule.ext (TruncatedWittVector.ext fun i ↦ ?_)⟩
    rw [coeff_map, coeff_mk]; exact (hcoord i).choose_spec
  · rw [← ha]
    refine WittGaloisModule.ext (TruncatedWittVector.ext fun i ↦ ?_)
    rw [WittGaloisModule.val_smul, coeff_map, coeff_map, algEquiv_toRingHom_apply,
      AlgEquiv.commutes]

/-- Canonical additive isomorphism `W_n(K) ≃+ H⁰(G_K, W_n(K^sep))` identifying truncated Witt
vectors over `K` with the Galois invariants of `WittGaloisModule K p n`. -/
noncomputable def baseWittEquivInvariants :
    TruncatedWittVector p n K ≃+ H0 (AbsoluteGaloisGroup K) (WittGaloisModule K p n) :=
  AddEquiv.ofBijective
    (((WittGaloisModule.equivTruncatedWitt K p n).symm.toAddMonoidHom.comp
      (TruncatedWittVector.map (algebraMap K (SeparableClosure K))).toAddMonoidHom).codRestrict _
        fun a ↦ (mem_H0_wittGaloisModule_iff K p n).2 ⟨a, rfl⟩)
    ⟨fun a b h ↦
      map_injective (algebraMap K (SeparableClosure K))
        (algebraMap K (SeparableClosure K)).injective
        (congrArg (fun z : H0 (AbsoluteGaloisGroup K) (WittGaloisModule K p n) ↦ z.1.val) h),
     fun u ↦ by obtain ⟨a, ha⟩ :=
       (mem_H0_wittGaloisModule_iff K p n).1 u.2; exact ⟨a, Subtype.ext ha⟩⟩

/-- Underlying element of `baseWittEquivInvariants K p n a`. -/
@[simp, grind =]
theorem coe_baseWittEquivInvariants (a : TruncatedWittVector p n K) :
    (baseWittEquivInvariants K p n a : WittGaloisModule K p n) =
      ⟨TruncatedWittVector.map (algebraMap K (SeparableClosure K)) a⟩ := by rfl

/-- For a surjective continuous character
`χ : AbsoluteGaloisGroup K →ₜ* Multiplicative (ZMod (p ^ n))`, the fixed field
`L = IntermediateField.fixedField χ.toMonoidHom.ker` is a finite cyclic Galois extension of `K` of
degree `p ^ n` with `Gal(L/K) ≃* Multiplicative (ZMod (p ^ n))`. -/
theorem exists_cyclicPn_extension_of_surjective_char
    (χ : AbsoluteGaloisGroup K →ₜ* Multiplicative (ZMod (p ^ n)))
    (hsurj : Function.Surjective χ) :
    let L : IntermediateField K (SeparableClosure K) :=
      IntermediateField.fixedField χ.toMonoidHom.ker
    FiniteDimensional K L ∧ IsGalois K L ∧ Module.finrank K L = p ^ n ∧
      Nonempty (Gal(L/K) ≃* Multiplicative (ZMod (p ^ n))) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  have hopen : IsOpen (χ.toMonoidHom.ker : Set (AbsoluteGaloisGroup K)) :=
    (isOpen_discrete ({1} : Set (Multiplicative (ZMod (p ^ n))))).preimage χ.continuous
  let H : ClosedSubgroup (AbsoluteGaloisGroup K) :=
    ⟨χ.toMonoidHom.ker, Subgroup.isClosed_of_isOpen χ.toMonoidHom.ker hopen⟩
  let L : IntermediateField K (SeparableClosure K) := IntermediateField.fixedField H.1
  have hfix : L.fixingSubgroup = H.1 := InfiniteGalois.fixingSubgroup_fixedField H
  have hfin_gal : FiniteDimensional K L ∧ IsGalois K L := by
    rw [← InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L, hfix]
    exact ⟨hopen, χ.toMonoidHom.normal_ker⟩
  have : FiniteDimensional K L := hfin_gal.1
  have : IsGalois K L := hfin_gal.2
  let e : Gal(L/K) ≃* Multiplicative (ZMod (p ^ n)) :=
    (InfiniteGalois.normalAutEquivQuotient H).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective χ.toMonoidHom hsurj)
  have hcard : Module.finrank K L = p ^ n := by
    rw [← IsGalois.card_aut_eq_finrank K L, Nat.card_congr e.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨hfin_gal.1, hfin_gal.2, hcard, ⟨e⟩⟩

variable [CharP K p]

private theorem explicitCoeff0_baseWittEquivInvariants
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod (p ^ n))]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)), g • c = c)
    (x : TruncatedWittVector p n K) :
    explicitCoeff0 (AbsoluteGaloisGroup K) (WittGaloisModule K p n)
        (wittArtinSchreierShortExact K p n htriv).projDistribMulActionHom
        (baseWittEquivInvariants K p n x) =
      baseWittEquivInvariants K p n (wittArtinSchreierOp K p n x) := by
  apply Subtype.ext; apply WittGaloisModule.ext
  rw [coe_explicitCoeff0, DiscreteShortExact.projDistribMulActionHom_apply,
    wittArtinSchreierShortExact_proj, coe_baseWittEquivInvariants, coe_baseWittEquivInvariants,
    val_wittArtinSchreierSepEnd, map_wittArtinSchreierOp]

section ExplicitAction

variable [DistribMulAction (AbsoluteGaloisGroup K) (ZMod (p ^ n))]
  [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod (p ^ n))]
  (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)), g • c = c)

/-- The cohomological Artin–Schreier–Witt connecting homomorphism
`δ_{ASW} : W_n(K) →+ H¹(G_K, ZMod (p ^ n))`. -/
noncomputable def wittConnectingMap :
    TruncatedWittVector p n K →+ H1 (AbsoluteGaloisGroup K) (ZMod (p ^ n)) :=
  (wittArtinSchreierShortExact K p n htriv).explicitDelta0.comp
    (baseWittEquivInvariants K p n).toAddMonoidHom

/-- Evaluation of `wittConnectingMap` via `DiscreteShortExact.explicitDelta0`. -/
theorem wittConnectingMap_apply (a : TruncatedWittVector p n K) :
    wittConnectingMap K p n htriv a =
      (wittArtinSchreierShortExact K p n htriv).explicitDelta0
        (baseWittEquivInvariants K p n a) := by rfl

/-- The kernel of `wittConnectingMap K p n htriv` is the image of `wittArtinSchreierOp K p n`. -/
theorem ker_wittConnectingMap :
    (wittConnectingMap K p n htriv).ker = (wittArtinSchreierOp K p n).range :=
  (wittArtinSchreierShortExact K p n htriv).ker_explicitDelta0_comp
    (baseWittEquivInvariants K p n).injective (baseWittEquivInvariants K p n).surjective
    (explicitCoeff0_baseWittEquivInvariants K p n htriv)

/-- `wittConnectingMap K p n htriv` is surjective by Witt additive Hilbert 90. -/
theorem wittConnectingMap_surjective :
    Function.Surjective (wittConnectingMap K p n htriv) := by
  have := subsingleton_H1_wittGaloisModule K p n
  exact (wittArtinSchreierShortExact K p n htriv).explicitDelta0_surjective_of_subsingleton.comp
    (baseWittEquivInvariants K p n).surjective

/-- **Cohomological Artin–Schreier–Witt isomorphism**
`W_n(K) / wp_n(W_n(K)) ≃ₗ[ZMod (p ^ n)] H¹(G_K, ZMod (p ^ n))`. -/
noncomputable def artinSchreierWittH1LinearEquiv :
    ArtinSchreierWittQuotient K p n ≃ₗ[ZMod (p ^ n)]
      H1 (AbsoluteGaloisGroup K) (ZMod (p ^ n)) :=
  let toHom : ArtinSchreierWittQuotient K p n →+ H1 (AbsoluteGaloisGroup K) (ZMod (p ^ n)) :=
    QuotientAddGroup.lift (wittArtinSchreierOp K p n).range
      (wittConnectingMap K p n htriv) (ker_wittConnectingMap K p n htriv).ge
  have hinj : Function.Injective toHom :=
    (QuotientAddGroup.injective_lift_iff _ _ _).2 (ker_wittConnectingMap K p n htriv).symm
  have hsurj : Function.Surjective toHom := fun y ↦ by
    obtain ⟨a, rfl⟩ := wittConnectingMap_surjective K p n htriv y
    exact ⟨artinSchreierWittQuotientMk K p n a, rfl⟩
  LinearEquiv.ofBijective (toHom.toZModLinearMap (p ^ n)) ⟨hinj, hsurj⟩

/-- Evaluation of `artinSchreierWittH1LinearEquiv` on a cokernel class. -/
@[simp, grind =]
theorem artinSchreierWittH1LinearEquiv_mk (a : TruncatedWittVector p n K) :
    artinSchreierWittH1LinearEquiv K p n htriv (artinSchreierWittQuotientMk K p n a) =
      wittConnectingMap K p n htriv a := by rfl

end ExplicitAction

/-- **Pontryagin continuous-character Artin–Schreier–Witt duality**:
`W_n(K) / wp_n(W_n(K)) ≃ₗ[ZMod (p ^ n)] Hom_cont(G_K, ZMod (p ^ n))` as `ZMod (p ^ n)`-modules. -/
noncomputable def artinSchreierWittDualEquiv :
    ArtinSchreierWittQuotient K p n ≃ₗ[ZMod (p ^ n)]
      continuousZModDual (p ^ n) (AbsoluteGaloisGroup K) :=
  let _ := trivialZModAction (p ^ n) (AbsoluteGaloisGroup K)
  have : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod (p ^ n)) := ⟨continuous_snd⟩
  (artinSchreierWittH1LinearEquiv K p n fun _ _ ↦ rfl).trans
    (h1EquivContinuousZModDual fun _ _ ↦ rfl)

/-- Explicit characterization of the continuous character attached to a Witt vector `a : W_n(K)`
via any Witt root `x ∈ W_n(K^sep)` of `F_n(x) - x = a`:
`primeWittInclusion(χ_a(g)) = g(x) - x` for all `g ∈ AbsoluteGaloisGroup K`. -/
theorem primeWittInclusion_artinSchreierWittDualEquiv_mk
    (a : TruncatedWittVector p n K) {x : TruncatedWittVector p n (SeparableClosure K)}
    (hx :
      let _ : CharP (SeparableClosure K) p :=
        charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
      wittArtinSchreierOp (SeparableClosure K) p n x =
        TruncatedWittVector.map (algebraMap K (SeparableClosure K)) a)
    (g : AbsoluteGaloisGroup K) :
    let _ : CharP (SeparableClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
    primeWittInclusion (SeparableClosure K) p n
        (Multiplicative.toAdd
          (Additive.toMul
            (artinSchreierWittDualEquiv K p n (artinSchreierWittQuotientMk K p n a)) g)) =
      TruncatedWittVector.map g.toRingHom x - x := by
  let _ := trivialZModAction (p ^ n) (AbsoluteGaloisGroup K)
  have : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod (p ^ n)) := ⟨continuous_snd⟩
  let S := wittArtinSchreierShortExact K p n (htriv := fun _ _ ↦ rfl)
  have hmem : ∀ h : AbsoluteGaloisGroup K,
      ∃ c : ZMod (p ^ n), S.incl c = h • (⟨x⟩ : WittGaloisModule K p n) - ⟨x⟩ := fun h ↦ by
    refine (S.exact _).mp ?_
    rw [map_sub, S.proj_equivariant]
    apply WittGaloisModule.ext
    rw [WittGaloisModule.val_sub, WittGaloisModule.val_smul, WittGaloisModule.val_zero,
      wittArtinSchreierShortExact_proj, val_wittArtinSchreierSepEnd, hx,
      ← RingHom.comp_apply (TruncatedWittVector.map h.toRingHom), map_comp]
    have hcomp : h.toRingHom.comp (algebraMap K (SeparableClosure K)) =
        algebraMap K (SeparableClosure K) := RingHom.ext fun r ↦ h.commutes r
    rw [hcomp, sub_self]
  let κ : AbsoluteGaloisGroup K → ZMod (p ^ n) := fun h ↦ (hmem h).choose
  have hκ : ∀ h : AbsoluteGaloisGroup K,
      S.incl (κ h) = h • (⟨x⟩ : WittGaloisModule K p n) - ⟨x⟩ := fun h ↦ (hmem h).choose_spec
  have hdelta : wittConnectingMap K p n (fun _ _ ↦ rfl) a =
      H1pi (AbsoluteGaloisGroup K) (ZMod (p ^ n))
        ⟨κ, mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant hκ⟩ := by
    rw [wittConnectingMap_apply]
    exact S.explicitDelta0_apply (baseWittEquivInvariants K p n a) (b := ⟨x⟩)
      (WittGaloisModule.ext hx) hκ
  have heval : Multiplicative.toAdd
      (Additive.toMul
        (artinSchreierWittDualEquiv K p n (artinSchreierWittQuotientMk K p n a)) g) = κ g := by
    dsimp only [artinSchreierWittDualEquiv, LinearEquiv.trans_apply]
    rw [artinSchreierWittH1LinearEquiv_mk, hdelta]
    change Multiplicative.toAdd
      (Additive.toMul (h1EquivContinuousZModDual (fun _ _ ↦ rfl)
        ((⟨κ, mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant hκ⟩ :
          Z1 (AbsoluteGaloisGroup K) (ZMod (p ^ n))) :
          H1 (AbsoluteGaloisGroup K) (ZMod (p ^ n)))) g) = κ g
    rw [h1EquivContinuousZModDual_apply_mk]; rfl
  rw [heval]; exact congrArg WittGaloisModule.val (hκ g)

private theorem coeff_zero_primeWittInclusion [NeZero n] (R : Type*) [CommRing R] [CharP R p]
    (c : ZMod (p ^ n)) :
    (primeWittInclusion R p n c).coeff 0 =
      ZMod.castHom dvd_rfl R (ZMod.castHom (dvd_pow_self p (NeZero.ne n)) (ZMod p) c) := by
  have htr : TruncatedWittVector.truncate (NeZero.one_le (n := n)) (primeWittInclusion R p n c) =
      TruncatedWittVector.map (ZMod.castHom dvd_rfl R)
        (zmodEquivTrunc p 1
          (ZMod.castHom (pow_dvd_pow p (NeZero.one_le (n := n))) (ZMod (p ^ 1)) c)) := by
    change TruncatedWittVector.truncate (NeZero.one_le (n := n))
        (TruncatedWittVector.map (ZMod.castHom dvd_rfl R) (zmodEquivTrunc p n c)) = _
    rw [← map_truncate]
    exact congrArg (TruncatedWittVector.map (ZMod.castHom dvd_rfl R))
      (TruncatedWittVector.commutes' p 1 (NeZero.one_le (n := n)) c)
  have hc0 := congrArg (TruncatedWittVector.coeff (0 : Fin 1)) htr
  rw [coeff_truncate] at hc0; change (primeWittInclusion R p n c).coeff 0 = _ at hc0
  rw [hc0, coeff_map]; congr 1
  have hid : (lengthOneRingEquiv (p := p) (R := ZMod p)).toRingHom.comp
      ((zmodEquivTrunc p 1).toRingHom.comp
        (ZMod.castHom (pow_dvd_pow p (NeZero.one_le (n := n))) (ZMod (p ^ 1)))) =
      ZMod.castHom (dvd_pow_self p (NeZero.ne n)) (ZMod p) := Subsingleton.elim _ _
  exact RingHom.congr_fun hid c

private theorem surjective_of_zmodCast_ne_zero [NeZero n]
    {G : Type*} [Group G] (f : G →* Multiplicative (ZMod (p ^ n))) {g : G}
    (hg : ZMod.castHom (dvd_pow_self p (NeZero.ne n)) (ZMod p)
      (Multiplicative.toAdd (f g)) ≠ 0) : Function.Surjective f := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  set c : ZMod (p ^ n) := Multiplicative.toAdd (f g)
  have hndvd : ¬ p ∣ c.val := fun hdvd ↦ hg <| by
    have hcast : ZMod.castHom (dvd_pow_self p (NeZero.ne n)) (ZMod p) c = (c.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      rw [map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff]; exact hdvd
  have hcop : Nat.Coprime c.val (p ^ n) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd).symm.pow_right n
  have hunit : IsUnit c := by
    rw [← ZMod.natCast_zmod_val c]; exact (ZMod.isUnit_iff_coprime c.val (p ^ n)).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  intro y; let m : ℕ := (Multiplicative.toAdd y * ↑u⁻¹).val
  refine ⟨g ^ m, ?_⟩
  rw [map_pow]; apply Multiplicative.toAdd.injective; rw [toAdd_pow, nsmul_eq_mul]
  change (m : ZMod (p ^ n)) * c = Multiplicative.toAdd y
  rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]

/-- For `n ≥ 1` and `a : TruncatedWittVector p n K`, the continuous character attached to `a` under
`artinSchreierWittDualEquiv` is surjective onto `Multiplicative (ZMod (p ^ n))` if and only if
`a.coeff 0` does not lie in the scalar Artin–Schreier image `{r ^ p - r | r ∈ K}`. -/
theorem surjective_artinSchreierWittDualEquiv_mk_iff [NeZero n]
    (a : TruncatedWittVector p n K) :
    Function.Surjective
        (⇑(Additive.toMul
          (artinSchreierWittDualEquiv K p n (artinSchreierWittQuotientMk K p n a)))) ↔
      ∀ r : K, r ^ p - r ≠ a.coeff 0 := by
  obtain ⟨x, hx⟩ := wittArtinSchreierOp_surjective_of_isSepClosed p n (SeparableClosure K)
    (TruncatedWittVector.map (algebraMap K (SeparableClosure K)) a)
  set χ := Additive.toMul
    (artinSchreierWittDualEquiv K p n (artinSchreierWittQuotientMk K p n a))
  have hx0 : x.coeff 0 ^ p - x.coeff 0 = algebraMap K (SeparableClosure K) (a.coeff 0) := by
    have h0 := congrArg (constantCoeff p n (SeparableClosure K)) hx
    rw [wittArtinSchreierOp_apply, map_sub, constantCoeff_apply, constantCoeff_apply,
      constantCoeff_apply, coeff_frobeniusEnd, coeff_map] at h0
    exact h0
  have hchar0 : ∀ g : AbsoluteGaloisGroup K,
      ZMod.castHom dvd_rfl (SeparableClosure K)
        (ZMod.castHom (dvd_pow_self p (NeZero.ne n)) (ZMod p) (Multiplicative.toAdd (χ g))) =
        g (x.coeff 0) - x.coeff 0 := fun g ↦ by
    have hg := congrArg (constantCoeff p n (SeparableClosure K))
      (primeWittInclusion_artinSchreierWittDualEquiv_mk K p n a hx g)
    rw [map_sub, constantCoeff_apply, constantCoeff_apply, constantCoeff_apply,
      coeff_zero_primeWittInclusion, coeff_map, algEquiv_toRingHom_apply] at hg
    exact hg
  refine ⟨fun hsurj r hr ↦ ?_, fun hnot ↦ ?_⟩
  · have hdiff : (x.coeff 0 - algebraMap K (SeparableClosure K) r) ^ p =
        x.coeff 0 - algebraMap K (SeparableClosure K) r := by
      rw [sub_pow_char]
      have h1 : x.coeff 0 ^ p - x.coeff 0 =
          algebraMap K (SeparableClosure K) r ^ p - algebraMap K (SeparableClosure K) r := by
        rw [hx0, ← hr, map_sub, map_pow]
      linear_combination h1
    have hmem : x.coeff 0 - algebraMap K (SeparableClosure K) r ∈
        Set.range (ZMod.castHom dvd_rfl (SeparableClosure K)) := by
      have : x.coeff 0 - algebraMap K (SeparableClosure K) r ∈
          frobeniusFixedSubring (SeparableClosure K) p 1 := by
        rw [mem_frobeniusFixedSubring, pow_one]; exact hdiff
      rwa [ExpChar.frobeniusFixedSubring_one_eq_range_castHom] at this
    obtain ⟨c, hc⟩ := hmem
    have hfix : ∀ g : AbsoluteGaloisGroup K, g (x.coeff 0) = x.coeff 0 := fun g ↦ by
      have h1 : g (x.coeff 0 - algebraMap K (SeparableClosure K) r) =
          x.coeff 0 - algebraMap K (SeparableClosure K) r := by
        rw [← hc]
        exact RingHom.congr_fun
          (Subsingleton.elim (g.toRingHom.comp (ZMod.castHom dvd_rfl (SeparableClosure K)))
            (ZMod.castHom dvd_rfl (SeparableClosure K))) c
      rw [map_sub, g.commutes] at h1; exact sub_left_inj.mp h1
    obtain ⟨g, hg⟩ := hsurj (Multiplicative.ofAdd (1 : ZMod (p ^ n)))
    have h0 := hchar0 g
    rw [hg, toAdd_ofAdd, map_one, map_one, hfix g, sub_self] at h0; exact one_ne_zero h0
  · have hnotfixed : ¬ ∀ g : AbsoluteGaloisGroup K, g (x.coeff 0) = x.coeff 0 := fun hfix ↦ by
      obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (x.coeff 0)).2 hfix
      apply hnot r; apply (algebraMap K (SeparableClosure K)).injective
      rw [map_sub, map_pow, hr, hx0]
    push Not at hnotfixed; obtain ⟨g, hg⟩ := hnotfixed
    refine surjective_of_zmodCast_ne_zero p n χ.toMonoidHom (g := g) fun h0 ↦ ?_
    have hc := hchar0 g
    change ZMod.castHom (dvd_pow_self p (NeZero.ne n)) (ZMod p) (Multiplicative.toAdd (χ g)) = 0
      at h0
    rw [h0, map_zero] at hc; exact hg (sub_eq_zero.mp hc.symm)

/-- For `n ≥ 1`, `a : W_n(K)` with `a.coeff 0 ∉ wp(K)`, and any Witt root `x ∈ W_n(K^sep)` of
`wp_n(x) = a`, the intermediate field `K⟮x_0, ..., x_{n-1}⟯` equals the fixed field of the
Artin–Schreier–Witt character `χ_a` and is a cyclic Galois extension of `K` of degree `p ^ n`. -/
theorem adjoin_wittRoot_cyclicPn [NeZero n]
    (a : TruncatedWittVector p n K) (ha : ∀ r : K, r ^ p - r ≠ a.coeff 0)
    {x : TruncatedWittVector p n (SeparableClosure K)}
    (hx :
      let _ : CharP (SeparableClosure K) p :=
        charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
      wittArtinSchreierOp (SeparableClosure K) p n x =
        TruncatedWittVector.map (algebraMap K (SeparableClosure K)) a) :
    let L : IntermediateField K (SeparableClosure K) :=
      IntermediateField.adjoin K (Set.range x.coeff)
    L = IntermediateField.fixedField
        (Additive.toMul
          (artinSchreierWittDualEquiv K p n
            (artinSchreierWittQuotientMk K p n a))).toMonoidHom.ker ∧
      FiniteDimensional K L ∧ IsGalois K L ∧ Module.finrank K L = p ^ n ∧
      Nonempty (Gal(L/K) ≃* Multiplicative (ZMod (p ^ n))) := by
  let χ := Additive.toMul
    (artinSchreierWittDualEquiv K p n (artinSchreierWittQuotientMk K p n a))
  have hχ := primeWittInclusion_artinSchreierWittDualEquiv_mk K p n a hx
  have hsurj : Function.Surjective χ :=
    (surjective_artinSchreierWittDualEquiv_mk_iff K p n a).2 ha
  let L : IntermediateField K (SeparableClosure K) :=
    IntermediateField.adjoin K (Set.range x.coeff)
  have hfix : L.fixingSubgroup = χ.toMonoidHom.ker := by
    ext g; rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun hg ↦ ?_, fun hg y hy ↦ ?_⟩
    · apply Multiplicative.toAdd.injective; rw [toAdd_one]
      apply primeWittInclusion_injective (SeparableClosure K) p n
      change primeWittInclusion (SeparableClosure K) p n (Multiplicative.toAdd (χ g)) = _
      rw [map_zero, hχ g, sub_eq_zero]
      exact TruncatedWittVector.ext fun i ↦ by
        rw [coeff_map, algEquiv_toRingHom_apply]
        exact hg (x.coeff i) (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
    · have hmap : TruncatedWittVector.map g.toRingHom x = x := by
        have h := hχ g
        change primeWittInclusion (SeparableClosure K) p n
          (Multiplicative.toAdd (χ.toMonoidHom g)) = _ at h
        rw [hg, toAdd_one, map_zero] at h; exact sub_eq_zero.mp h.symm
      have hle : L ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
        rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
        change x.coeff i ∈ IntermediateField.fixedField (Subgroup.zpowers g)
        rw [IntermediateField.mem_fixedField_iff]; intro τ hτ
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
        have hg_i : g (x.coeff i) = x.coeff i := by
          simpa only [coeff_map, algEquiv_toRingHom_apply] using
            congrArg (TruncatedWittVector.coeff i) hmap
        have hz : ∀ m : ℤ, (g ^ m) (x.coeff i) = x.coeff i := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ihm => rw [zpow_add_one, AlgEquiv.mul_apply, hg_i, ihm]
          | pred m ihm =>
            rw [zpow_sub_one, AlgEquiv.mul_apply]
            have : g⁻¹ (x.coeff i) = x.coeff i := by
              apply g.injective; rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hg_i]
            rw [this, ihm]
        exact hz k
      exact (IntermediateField.mem_fixedField_iff (Subgroup.zpowers g) y).mp (hle hy) g
        (Subgroup.mem_zpowers g)
  have hLeq : L = IntermediateField.fixedField χ.toMonoidHom.ker := by
    rw [← hfix, InfiniteGalois.fixedField_fixingSubgroup]
  have hcyc := exists_cyclicPn_extension_of_surjective_char K p n χ hsurj
  rw [← hLeq] at hcyc
  exact ⟨hLeq, hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2⟩

/-- **Artin–Schreier–Witt Pontryagin duality and cyclic `p^n`-extension classification**:
over any field `K` of prime characteristic `p` and for every `n : ℕ`:
1. `W_n(K) / wp_n(W_n(K)) ≃+ H¹(G_K, ZMod (p ^ n))` for every trivial `G_K`-action on
   `ZMod (p ^ n)`;
2. `W_n(K) / wp_n(W_n(K)) ≃+ Additive (G_K →ₜ* Multiplicative (ZMod (p ^ n)))`;
3. every surjective continuous character `χ : G_K →ₜ* Multiplicative (ZMod (p ^ n))` yields a finite
   cyclic Galois intermediate field `L` of degree `p ^ n` with
   `Gal(L/K) ≃* Multiplicative (ZMod (p ^ n))`;
4. for `n ≥ 1`, every `a ∈ W_n(K)` with `a.coeff 0 ∉ wp(K)` generates such a cyclic degree-`p^n`
   Galois extension via any Witt root of `wp_n(x) = a`. -/
theorem artinSchreierWitt_cyclicPn_pontryaginDual :
    (∀ [DistribMulAction (AbsoluteGaloisGroup K) (ZMod (p ^ n))]
       [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod (p ^ n))],
       (∀ (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)), g • c = c) →
       Nonempty (ArtinSchreierWittQuotient K p n ≃+
         H1 (AbsoluteGaloisGroup K) (ZMod (p ^ n)))) ∧
      Nonempty (ArtinSchreierWittQuotient K p n ≃+
        Additive (AbsoluteGaloisGroup K →ₜ* Multiplicative (ZMod (p ^ n)))) ∧
      (∀ (χ : AbsoluteGaloisGroup K →ₜ* Multiplicative (ZMod (p ^ n))),
        Function.Surjective χ →
        ∃ L : IntermediateField K (SeparableClosure K),
          FiniteDimensional K L ∧ IsGalois K L ∧ Module.finrank K L = p ^ n ∧
          Nonempty (Gal(L/K) ≃* Multiplicative (ZMod (p ^ n)))) ∧
      (∀ [NeZero n] (a : TruncatedWittVector p n K),
        (∀ r : K, r ^ p - r ≠ a.coeff 0) →
        ∃ (x : TruncatedWittVector p n (SeparableClosure K)),
          (let _ : CharP (SeparableClosure K) p :=
             charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
           wittArtinSchreierOp (SeparableClosure K) p n x =
             TruncatedWittVector.map (algebraMap K (SeparableClosure K)) a) ∧
          let L : IntermediateField K (SeparableClosure K) :=
            IntermediateField.adjoin K (Set.range x.coeff)
          FiniteDimensional K L ∧ IsGalois K L ∧ Module.finrank K L = p ^ n ∧
            Nonempty (Gal(L/K) ≃* Multiplicative (ZMod (p ^ n)))) := by
  refine ⟨fun htriv ↦ ⟨(artinSchreierWittH1LinearEquiv K p n htriv).toAddEquiv⟩,
    ⟨(artinSchreierWittDualEquiv K p n).toAddEquiv⟩,
    fun χ hsurj ↦ ⟨IntermediateField.fixedField χ.toMonoidHom.ker,
      exists_cyclicPn_extension_of_surjective_char K p n χ hsurj⟩,
    fun a ha ↦ ?_⟩
  obtain ⟨x, hx⟩ := wittArtinSchreierOp_surjective_of_isSepClosed p n (SeparableClosure K)
    (TruncatedWittVector.map (algebraMap K (SeparableClosure K)) a)
  have hcyc := adjoin_wittRoot_cyclicPn K p n a ha hx
  exact ⟨x, hx, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1, hcyc.2.2.2.2⟩

end InvariantsAndDuality

/-! ### 3. Vanishing of `H²(G_K, ZMod (p ^ n))` and Characteristic-`p` `cd_p(G_K) ≤ 1` -/

section CohomologicalDimension

variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- **Vanishing of `H²(G_K, ZMod (p ^ n))` in characteristic `p`**: for every `n : ℕ` and any
trivial `AbsoluteGaloisGroup K`-action on `ZMod (p ^ n)`, the explicit second continuous cohomology
group `H²(G_K, ZMod (p ^ n))` is a subsingleton. -/
theorem subsingleton_H2_zmodPow (n : ℕ)
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod (p ^ n))]
    [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod (p ^ n))]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)), g • c = c) :
    Subsingleton (H2 (AbsoluteGaloisGroup K) (ZMod (p ^ n))) := by
  have := subsingleton_H1_wittGaloisModule K p n
  have := subsingleton_H2_wittGaloisModule K p n
  exact (wittArtinSchreierShortExact K p n htriv)
    |>.explicitDelta1_bijective_of_subsingleton.2.subsingleton

private noncomputable def wittOneShortExactULift
    [DistribMulAction (AbsoluteGaloisGroup K) (ULift.{u} (ZMod (p ^ 1)))]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ULift.{u} (ZMod (p ^ 1))), g • c = c) :
    DiscreteShortExact (AbsoluteGaloisGroup K) (ULift.{u} (ZMod (p ^ 1)))
      (WittGaloisModule K p 1) (WittGaloisModule K p 1) where
  incl := (wittPrimeIncl K p 1).comp AddEquiv.ulift.toAddMonoidHom
  proj := wittArtinSchreierSepEnd K p 1
  incl_equivariant g c := by
    rw [htriv, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, smul_wittPrimeIncl]
  proj_equivariant := wittArtinSchreierSepEnd_equivariant K p 1
  incl_injective := (wittPrimeIncl_injective K p 1).comp ULift.down_injective
  proj_surjective := wittArtinSchreierSepEnd_surjective K p 1
  exact x := by
    rw [wittArtinSchreierSequence_exact K p 1 x]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨ULift.up c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c.down, hc⟩⟩

private theorem subsingleton_cohomFp_succ_succ_of_isClosed
    (H : Subgroup (AbsoluteGaloisGroup K))
    (hH : IsClosed (H : Set (AbsoluteGaloisGroup K))) (q : ℕ) :
    Subsingleton (cohomFp p H (q + 2)) := by
  let _ := trivialZModAction (p ^ 1) (AbsoluteGaloisGroup K)
  have : ContinuousSMul (AbsoluteGaloisGroup K) (ULift.{u} (ZMod (p ^ 1))) := ⟨continuous_snd⟩
  have : ContinuousSMul H (ULift.{u} (ZMod (p ^ 1))) := ⟨continuous_snd⟩
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hiso : ofDiscreteModule ℤ H (WittGaloisModule K p 1) ≅
      ofDiscreteModule ℤ H (ForcedDiscrete (SeparableClosure K)) :=
    ofDiscreteModuleIso (R := ℤ) (G := H) (wittGaloisModuleOneEquiv K p).toIntLinearEquiv
      fun g x ↦ wittGaloisModuleOneEquiv_equivariant K p g.1 x
  have : Subsingleton (continuousCohomology (q + 1)
      (ofDiscreteModule ℤ H (WittGaloisModule K p 1))) := by
    have := subsingleton_continuousCohomology_succ_forcedDiscrete_of_isClosed K H hH q
    exact ContinuousCohomology.subsingleton_continuousCohomology_of_iso hiso (q + 1)
  have : Subsingleton (continuousCohomology (q + 2)
      (ofDiscreteModule ℤ H (WittGaloisModule K p 1))) := by
    have := subsingleton_continuousCohomology_succ_forcedDiscrete_of_isClosed K H hH (q + 1)
    exact ContinuousCohomology.subsingleton_continuousCohomology_of_iso hiso (q + 2)
  have : IsIso (((wittOneShortExactULift K p fun _ _ ↦ rfl).restrict H).delta (q + 1)) :=
    ((wittOneShortExactULift K p fun _ _ ↦ rfl).restrict H).isIso_delta (q + 1)
  have hSub : Subsingleton (continuousCohomology (q + 2)
      (ofDiscreteModule ℤ H (ULift.{u} (ZMod (p ^ 1))))) :=
    (asIso (((wittOneShortExactULift K p fun _ _ ↦ rfl).restrict H).delta (q + 1)))
      |>.toContinuousLinearEquiv.toEquiv.symm.subsingleton
  have hcard : Nat.card (ULift.{u} (ZMod (p ^ 1))) = p := by
    rw [Nat.card_congr Equiv.ulift, Nat.card_zmod, pow_one]
  exact (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
    (ULift.{u} (ZMod (p ^ 1))) hcard (fun _ _ ↦ rfl) (q + 2)).1 hSub

/-- For a field `K` of prime characteristic `p` and every `q : ℕ`,
`cohomFp p (AbsoluteGaloisGroup K) (q + 2)` vanishes. -/
theorem subsingleton_cohomFp_succ_succ_of_charP (q : ℕ) :
    Subsingleton (cohomFp p (AbsoluteGaloisGroup K) (q + 2)) := by
  have := subsingleton_cohomFp_succ_succ_of_isClosed K p ⊤ isClosed_univ q
  let eTop : (⊤ : Subgroup (AbsoluteGaloisGroup K)) ≃ₜ* AbsoluteGaloisGroup K :=
    { Subgroup.topEquiv with
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact (cohomFpLinearEquiv p eTop (q + 2)).toEquiv.symm.subsingleton

/-- **Witt–Serre bound**: for any field `K` of prime characteristic `p`,
`cohomologicalDimensionAt p (AbsoluteGaloisGroup K) ≤ 1`. -/
theorem cohomologicalDimensionAt_le_one_of_charP :
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) ≤ 1 := by
  obtain ⟨P, hP⟩ := exists_isProPSylow p (AbsoluteGaloisGroup K)
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isClosed.isCompact
  rw [hP.cohomologicalDimensionAt_eq]
  exact_mod_cast (hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 1).2
    (subsingleton_cohomFp_succ_succ_of_isClosed K p P hP.isClosed 0)

/-- **Characteristic-`p` cohomological `p`-dimension bound (`cd_p(G_K) ≤ 1`)**:
for any field `K` of prime characteristic `p`:
1. `cohomologicalDimensionAt p (AbsoluteGaloisGroup K) ≤ 1`;
2. `cohomFp p (AbsoluteGaloisGroup K) (q + 2)` vanishes for every `q : ℕ`;
3. `H²(AbsoluteGaloisGroup K, ZMod (p ^ n))` vanishes for every `n : ℕ` and any trivial Galois
   action on `ZMod (p ^ n)`. -/
theorem charP_cohomologicalPDimension_atMostOne :
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) ≤ 1 ∧
      (∀ q : ℕ, Subsingleton (cohomFp p (AbsoluteGaloisGroup K) (q + 2))) ∧
      (∀ (n : ℕ) [DistribMulAction (AbsoluteGaloisGroup K) (ZMod (p ^ n))]
         [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod (p ^ n))],
         (∀ (g : AbsoluteGaloisGroup K) (c : ZMod (p ^ n)), g • c = c) →
         Subsingleton (H2 (AbsoluteGaloisGroup K) (ZMod (p ^ n)))) :=
  ⟨cohomologicalDimensionAt_le_one_of_charP K p,
   subsingleton_cohomFp_succ_succ_of_charP K p,
   fun n _ _ htriv ↦ subsingleton_H2_zmodPow K p n htriv⟩

end CohomologicalDimension

/-! ### 4. Explicit Length-`2` Witt Formulas and Concrete Witnesses -/

section LengthTwoFormulas

variable (p : ℕ) {R : Type*} [CommRing R]

/-- The explicit Witt addition carry polynomial in coordinate `1`:
`S_1(u, v) = ∑_{0 < k < p} (C(p, k) / p) * u^k * v^(p - k)`. -/
def wittAddCarryOne (u v : R) : R :=
  ∑ k ∈ Finset.Ioo 0 p, ((p.choose k / p : ℕ) : R) * u ^ k * v ^ (p - k)

/-- Definitional expansion of `wittAddCarryOne`. -/
theorem wittAddCarryOne_def (u v : R) :
    wittAddCarryOne p u v =
      ∑ k ∈ Finset.Ioo 0 p, ((p.choose k / p : ℕ) : R) * u ^ k * v ^ (p - k) := by rfl

/-- At `p = 2`, the length-`2` Witt carry polynomial is `u * v`. -/
@[simp, grind =]
theorem wittAddCarryOne_two (u v : R) : wittAddCarryOne 2 u v = u * v := by
  rw [wittAddCarryOne_def]
  have hIoo : Finset.Ioo 0 2 = {1} := by decide
  rw [hIoo, Finset.sum_singleton]; norm_num

variable [Fact p.Prime]

private theorem add_pow_eq_pow_add_pow_add_p_mul_carry (u v : R) :
    (u + v) ^ p = u ^ p + v ^ p + (p : R) * wittAddCarryOne p u v := by
  have hp : p.Prime := Fact.out
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos), pow_zero, one_mul, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hset : (Finset.range p).erase 0 = Finset.Ioo 0 p := by
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega
  rw [hset, wittAddCarryOne_def, Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.Ioo 0 p, u ^ k * v ^ (p - k) * (p.choose k : R) =
      ∑ k ∈ Finset.Ioo 0 p, (p : R) * (((p.choose k / p : ℕ) : R) * u ^ k * v ^ (p - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk0, hkp⟩ := Finset.mem_Ioo.mp hk
    have hmul : p * (p.choose k / p) = p.choose k :=
      Nat.mul_div_cancel' (hp.dvd_choose_self (Nat.ne_of_gt hk0) hkp)
    have hcast : (p.choose k : R) = (p : R) * ((p.choose k / p : ℕ) : R) := by
      conv_lhs => rw [← hmul]
      rw [Nat.cast_mul]
    rw [hcast]; ring
  rw [hsum]; ring

/-- Explicit coordinate-`1` addition formula in `WittVector p R`:
`(x + y)_1 = x_1 + y_1 - ∑_{0 < k < p} (C(p, k) / p) * x_0^k * y_0^(p - k)`. -/
theorem wittVector_add_coeff_one (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 - wittAddCarryOne p (x.coeff 0) (y.coeff 0) := by
  let P := MvPolynomial (Fin 2 × ℕ) ℤ
  let X₀ : WittVector p P := WittVector.mk p fun i ↦ MvPolynomial.X (0, i)
  let Y₀ : WittVector p P := WittVector.mk p fun i ↦ MvPolynomial.X (1, i)
  have hg : WittVector.ghostComponent 1 (X₀ + Y₀) =
      WittVector.ghostComponent 1 X₀ + WittVector.ghostComponent 1 Y₀ := map_add _ _ _
  have hgw : ∀ z : WittVector p P,
      WittVector.ghostComponent 1 z = (p : P) * z.coeff 1 + z.coeff 0 ^ p := fun z ↦ by
    rw [WittVector.ghostComponent_apply, wittPolynomial_one, map_add, map_mul, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.aeval_X, eq_intCast,
      Int.cast_natCast]
  rw [hgw, hgw, hgw, WittVector.add_coeff_zero] at hg
  have hbin := add_pow_eq_pow_add_pow_add_p_mul_carry p (X₀.coeff 0) (Y₀.coeff 0)
  have hp_ne : ((p : ℕ) : P) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hP : (X₀ + Y₀).coeff 1 =
      X₀.coeff 1 + Y₀.coeff 1 - wittAddCarryOne p (X₀.coeff 0) (Y₀.coeff 0) :=
    mul_left_cancel₀ hp_ne (by linear_combination hg - hbin)
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    fun ik ↦ if ik.1 = 0 then x.coeff ik.2 else y.coeff ik.2
  have hφX : WittVector.map φ X₀ = x := WittVector.ext fun i ↦ by
    rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (0, i)
  have hφY : WittVector.map φ Y₀ = y := WittVector.ext fun i ↦ by
    rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (1, i)
  have hev := congrArg φ hP
  rw [← WittVector.map_coeff, map_add (WittVector.map φ), hφX, hφY, map_sub, map_add,
    ← WittVector.map_coeff, hφX, ← WittVector.map_coeff, hφY] at hev
  rw [hev]; congr 1
  simp only [wittAddCarryOne_def, map_sum, map_mul, map_pow, map_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← WittVector.map_coeff, hφX, ← WittVector.map_coeff, hφY]

/-- Explicit coordinate-`0` addition formula in `TruncatedWittVector p 2 R`. -/
theorem truncatedWittVector_add_coeff_zero (x y : TruncatedWittVector p 2 R) :
    (x + y).coeff 0 = x.coeff 0 + y.coeff 0 := by
  simpa only [constantCoeff_apply] using map_add (constantCoeff p 2 R) x y

/-- Explicit coordinate-`1` addition formula in `TruncatedWittVector p 2 R`:
`(x + y)_1 = x_1 + y_1 - ∑_{0 < k < p} (C(p, k) / p) * x_0^k * y_0^(p - k)`. -/
theorem truncatedWittVector_add_coeff_one (x y : TruncatedWittVector p 2 R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 - wittAddCarryOne p (x.coeff 0) (y.coeff 0) := by
  obtain ⟨u, rfl⟩ := WittVector.truncate_surjective p 2 R x
  obtain ⟨v, rfl⟩ := WittVector.truncate_surjective p 2 R y
  rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact wittVector_add_coeff_one p u v

/-- Explicit coordinate characterization of the length-`2` Artin–Schreier–Witt equation
`F_2(x) - x = a` in characteristic `p`:
`x_0^p - x_0 = a_0` and `x_1^p - x_1 = a_1 - wittAddCarryOne p x_0 a_0`. -/
theorem artinSchreierWitt_lengthTwo_iff [CharP R p] (x a : TruncatedWittVector p 2 R) :
    wittArtinSchreierOp R p 2 x = a ↔
      x.coeff 0 ^ p - x.coeff 0 = a.coeff 0 ∧
      x.coeff 1 ^ p - x.coeff 1 = a.coeff 1 - wittAddCarryOne p (x.coeff 0) (a.coeff 0) := by
  rw [wittArtinSchreierOp_apply, sub_eq_iff_eq_add',
    TruncatedWittVector.ext_iff, Fin.forall_fin_two]
  simp only [coeff_frobeniusEnd, truncatedWittVector_add_coeff_zero,
    truncatedWittVector_add_coeff_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩⟩

/-- In characteristic `2`, coordinate `1` of addition in `TruncatedWittVector 2 2 R` is
`x_1 + y_1 + x_0 * y_0`. -/
theorem truncatedWittVector_charTwo_add_coeff_one [CharP R 2]
    (x y : TruncatedWittVector 2 2 R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + x.coeff 0 * y.coeff 0 := by
  rw [truncatedWittVector_add_coeff_one, wittAddCarryOne_two, CharTwo.sub_eq_add]

/-- Explicit length-`2` Artin–Schreier–Witt equation in characteristic `2`:
`wp_2(x) = a ↔ x_0^2 - x_0 = a_0 ∧ x_1^2 - x_1 = a_1 + x_0 * a_0`. -/
theorem artinSchreierWitt_charTwo_lengthTwo_iff [CharP R 2]
    (x a : TruncatedWittVector 2 2 R) :
    wittArtinSchreierOp R 2 2 x = a ↔
      x.coeff 0 ^ 2 - x.coeff 0 = a.coeff 0 ∧
      x.coeff 1 ^ 2 - x.coeff 1 = a.coeff 1 + x.coeff 0 * a.coeff 0 := by
  rw [artinSchreierWitt_lengthTwo_iff, wittAddCarryOne_two, CharTwo.sub_eq_add (a.coeff 1)]

end LengthTwoFormulas

section Witnesses

variable (p : ℕ) [Fact p.Prime]

-- Concrete length-`2` witness over the prime field `ZMod p`: `|ASW_2(ZMod p)| = p ^ 2`,
-- `cd_p(G_{ZMod p}) = 1`, `Hom_cont(G_{ZMod p}, ZMod (p^2)) ≃ ZMod (p^2)`, and `ZMod p`
-- admits a cyclic Galois extension of degree `p ^ 2` inside `SeparableClosure (ZMod p)`.
example :
    Nat.card (ArtinSchreierWittQuotient (ZMod p) p 2) = p ^ 2 ∧
      cohomologicalDimensionAt.{0} p (AbsoluteGaloisGroup (ZMod p)) = 1 ∧
      Nonempty (continuousZModDual (p ^ 2) (AbsoluteGaloisGroup (ZMod p)) ≃ₗ[ZMod (p ^ 2)]
        ZMod (p ^ 2)) ∧
      ∃ L : IntermediateField (ZMod p) (SeparableClosure (ZMod p)),
        FiniteDimensional (ZMod p) L ∧ IsGalois (ZMod p) L ∧
        Module.finrank (ZMod p) L = p ^ 2 ∧
        Nonempty (Gal(L/(ZMod p)) ≃* Multiplicative (ZMod (p ^ 2))) := by
  have hcard : Nat.card (ArtinSchreierWittQuotient (ZMod p) p 2) = p ^ 2 := by
    rw [Nat.card_congr (artinSchreierWittQuotientZModLinearEquiv p 2).toEquiv, Nat.card_zmod]
  have hnt1 : Nontrivial (cohomFp p (AbsoluteGaloisGroup (ZMod p)) 1) := by
    have hnt_dual : Nontrivial (continuousZModDual (p ^ 1) (AbsoluteGaloisGroup (ZMod p))) :=
      have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact (Fact.out : p.Prime).one_lt⟩
      ((artinSchreierWittDualEquiv (ZMod p) p 1).symm.trans
        (artinSchreierWittQuotientZModLinearEquiv p 1)).symm.injective.nontrivial
    have : Nontrivial (continuousZModDual p (AbsoluteGaloisGroup (ZMod p))) := by
      simpa only [pow_one] using hnt_dual
    exact (cohomFpLinearEquivContinuousZModDual p
      (AbsoluteGaloisGroup (ZMod p))).symm.injective.nontrivial
  have hcd : cohomologicalDimensionAt.{0} p (AbsoluteGaloisGroup (ZMod p)) = 1 :=
    (cohomologicalDimensionAt_le_one_of_charP (ZMod p) p).antisymm
      (le_cohomologicalDimensionAt_of_nontrivial_cohomFp hnt1)
  refine ⟨hcard, hcd,
    ⟨(artinSchreierWittDualEquiv (ZMod p) p 2).symm.trans
      (artinSchreierWittQuotientZModLinearEquiv p 2)⟩, ?_⟩
  have ha : ∀ r : ZMod p, r ^ p - r ≠ (1 : TruncatedWittVector p 2 (ZMod p)).coeff 0 := fun r ↦ by
    have h1 : (1 : TruncatedWittVector p 2 (ZMod p)).coeff 0 = 1 := by
      simpa only [constantCoeff_apply] using map_one (constantCoeff p 2 (ZMod p))
    rw [ZMod.pow_card, sub_self, h1]; exact zero_ne_one
  obtain ⟨x, _, hfin, hgal, hdeg, heq⟩ :=
    (artinSchreierWitt_cyclicPn_pontryaginDual (ZMod p) p 2).2.2.2 1 ha
  exact ⟨IntermediateField.adjoin (ZMod p) (Set.range x.coeff), hfin, hgal, hdeg, heq⟩

-- Concrete length-`2` witness over `SeparableClosure (ZMod p)`: `ASW_2(𝔽_p^sep)` is trivial,
-- `cd_p(G_{𝔽_p^sep}) = 0`, and `Hom_cont(G_{𝔽_p^sep}, ZMod (p^2))` is trivial.
example :
    let _ : CharP (SeparableClosure (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (SeparableClosure (ZMod p))).injective p
    Subsingleton (ArtinSchreierWittQuotient (SeparableClosure (ZMod p)) p 2) ∧
      cohomologicalDimensionAt.{0} p (AbsoluteGaloisGroup (SeparableClosure (ZMod p))) = 0 ∧
      Subsingleton (continuousZModDual (p ^ 2)
        (AbsoluteGaloisGroup (SeparableClosure (ZMod p)))) := by
  let _ : CharP (SeparableClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (SeparableClosure (ZMod p))).injective p
  have hsub : Subsingleton (ArtinSchreierWittQuotient (SeparableClosure (ZMod p)) p 2) := by
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    have hz : ∀ q : ArtinSchreierWittQuotient (SeparableClosure (ZMod p)) p 2, q = 0 := fun q ↦ by
      obtain ⟨x, rfl⟩ := artinSchreierWittQuotientMk_surjective _ p 2 q
      rw [artinSchreierWittQuotientMk_eq_zero_iff]
      exact wittArtinSchreierOp_surjective_of_isSepClosed p 2 (SeparableClosure (ZMod p)) x
    rw [hz q₁, hz q₂]
  have hcd0 : cohomologicalDimensionAt.{0} p
      (AbsoluteGaloisGroup (SeparableClosure (ZMod p))) = 0 := by
    rw [cohomologicalDimensionAt_eq_zero_iff]
    intro M _ _ _ _ _ _ i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
    infer_instance
  exact ⟨hsub, hcd0,
    (artinSchreierWittDualEquiv (SeparableClosure (ZMod p)) p 2).toEquiv.symm.subsingleton⟩

end Witnesses

end PaperLib.FieldTheory.BlumCasusWitt
