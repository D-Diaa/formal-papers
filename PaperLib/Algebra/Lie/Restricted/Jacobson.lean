module

public import PaperLib.Algebra.Lie.Restricted.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.Lie.Cohomology.LowDegree

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding

/-!
# Jacobson's Basis Theorem, Central Uniqueness, and Cohomological Restrictability

Jacobson's structural classification of restricted Lie algebra structures on a Lie algebra `L`
over a commutative ring `R` of prime characteristic `p`:

* **Central differences and uniqueness**: any two `RestrictedLieAlgebra R p L` structures differ
  by an additive `p`-semilinear map into `LieAlgebra.center R L`, and conversely adding such a
  central map produces another `RestrictedLieAlgebra` (`pMap_sub_pMap_mem_center`,
  `ofAddCentral`). Consequently two `p`-maps agreeing on a spanning set (or basis) are equal
  (`pMap_eq_of_eqOn_span_eq_top`, `pMap_eq_of_basis_eq`), and centerless Lie algebras admit at
  most one restricted structure (`ext_of_center_eq_bot`).
* **Jacobson's basis theorem**: given a basis `b : Module.Basis ι R L` and elements `y : ι → L`
  satisfying `LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p` for all `i : ι`, there exists
  a unique `p`-map extending `b i ↦ y i` (`existsUnique_pMap_of_basis`, `ofBasis`,
  `pMap_ofBasis_apply`).
* **Cohomological restrictability**: whenever `ad (b i) ^ p` is inner for every basis vector (in
  particular whenever `H¹(L, L) = 0`), `L` admits a restricted structure
  (`nonempty_restrictedLieAlgebra_of_basis_of_subsingleton_firstCohomology`,
  `nonempty_restrictedLieAlgebra_of_subsingleton_firstCohomology`).
* **Witnesses**: a concrete non-abelian 2-dimensional Lie algebra over `ZMod p` with
  `H¹(L, L) = 0`, a central-difference separation witness, and a non-restrictable 3-dimensional
  Lie algebra over `ZMod 2`.
-/

public section

namespace RestrictedLieAlgebra

section Uniqueness

section

variable {R : Type*} {p : ℕ} {L : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
  [LieRing L] [LieAlgebra R L]

/-- Two `RestrictedLieAlgebra R p L` structures are equal if and only if their `p`-maps agree
pointwise. -/
@[ext]
theorem ext {inst₁ inst₂ : RestrictedLieAlgebra R p L}
    (h : ∀ x : L, inst₁.pMap x = inst₂.pMap x) : inst₁ = inst₂ := by
  cases inst₁; cases inst₂; congr; exact funext h

/-- The pointwise difference of the `p`-maps of any two restricted Lie algebra structures on `L`
lies in the center `LieAlgebra.center R L`. -/
theorem pMap_sub_pMap_mem_center (inst₁ inst₂ : RestrictedLieAlgebra R p L) (x : L) :
    inst₁.pMap x - inst₂.pMap x ∈ LieAlgebra.center R L := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro z
  rw [lie_sub, inst₁.lie_pMap', inst₂.lie_pMap', sub_self]

/-- The difference of two `p`-maps on the same Lie algebra is additive. -/
theorem pMap_sub_pMap_add (inst₁ inst₂ : RestrictedLieAlgebra R p L) (x y : L) :
    inst₁.pMap (x + y) - inst₂.pMap (x + y) =
      (inst₁.pMap x - inst₂.pMap x) + (inst₁.pMap y - inst₂.pMap y) := by
  rw [inst₁.pMap_add', inst₂.pMap_add']
  abel

/-- The difference of two `p`-maps on the same Lie algebra is `p`-semilinear. -/
theorem pMap_sub_pMap_smul (inst₁ inst₂ : RestrictedLieAlgebra R p L) (c : R) (x : L) :
    inst₁.pMap (c • x) - inst₂.pMap (c • x) = c ^ p • (inst₁.pMap x - inst₂.pMap x) := by
  rw [inst₁.pMap_smul', inst₂.pMap_smul', smul_sub]

end

/-- Perturbing a restricted Lie algebra structure by an additive `p`-semilinear map taking values
in `LieAlgebra.center R L` yields another restricted Lie algebra structure on `L`. -/
@[expose, instance_reducible]
def ofAddCentral (R : Type*) (p : ℕ) (L : Type*) [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L] (inst : RestrictedLieAlgebra R p L) (g : L → L)
    (hg_add : ∀ x y : L, g (x + y) = g x + g y)
    (hg_smul : ∀ (c : R) (x : L), g (c • x) = c ^ p • g x)
    (hg_center : ∀ x : L, g x ∈ LieAlgebra.center R L) :
    RestrictedLieAlgebra R p L where
  pMap x := inst.pMap x + g x
  pMap_smul' c x := by rw [inst.pMap_smul', hg_smul, smul_add]
  lie_pMap' x y := by
    have hz : ⁅x, g y⁆ = 0 := (LieModule.mem_maxTrivSubmodule R L L (g y)).mp (hg_center y) x
    rw [lie_add, hz, add_zero, inst.lie_pMap']
  pMap_add' x y := by rw [inst.pMap_add', hg_add]; abel

section

variable {R : Type*} {p : ℕ} {L : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
  [LieRing L] [LieAlgebra R L]

/-- Definitional equality for the `p`-map of `RestrictedLieAlgebra.ofAddCentral`. -/
theorem pMap_ofAddCentral (inst : RestrictedLieAlgebra R p L) (g : L → L)
    (hg_add : ∀ x y : L, g (x + y) = g x + g y)
    (hg_smul : ∀ (c : R) (x : L), g (c • x) = c ^ p • g x)
    (hg_center : ∀ x : L, g x ∈ LieAlgebra.center R L) :
    (ofAddCentral R p L inst g hg_add hg_smul hg_center).pMap = fun x ↦ inst.pMap x + g x := rfl

/-- Evaluation formula for the `p`-map of `RestrictedLieAlgebra.ofAddCentral`. -/
theorem pMap_ofAddCentral_apply (inst : RestrictedLieAlgebra R p L) (g : L → L)
    (hg_add : ∀ x y : L, g (x + y) = g x + g y)
    (hg_smul : ∀ (c : R) (x : L), g (c • x) = c ^ p • g x)
    (hg_center : ∀ x : L, g x ∈ LieAlgebra.center R L) (x : L) :
    (ofAddCentral R p L inst g hg_add hg_smul hg_center).pMap x = inst.pMap x + g x := rfl

/-- If two `p`-maps on `L` agree on a set `s` spanning `L` over `R`, then they agree everywhere on
`L`. -/
theorem pMap_eq_of_eqOn_span_eq_top (inst₁ inst₂ : RestrictedLieAlgebra R p L) {s : Set L}
    (hs : Submodule.span R s = ⊤) (heq : Set.EqOn inst₁.pMap inst₂.pMap s) (x : L) :
    inst₁.pMap x = inst₂.pMap x := by
  let eqSub : Submodule R L :=
    { carrier := { z : L | inst₁.pMap z = inst₂.pMap z }
      add_mem' := fun {u v} hu hv ↦ by
        have h := pMap_sub_pMap_add inst₁ inst₂ u v
        rw [sub_eq_zero.mpr hu, sub_eq_zero.mpr hv, add_zero] at h
        exact sub_eq_zero.mp h
      zero_mem' := by
        let _ := inst₁
        have h1 : inst₁.pMap 0 = 0 := pMap_zero (R := R) (p := p)
        let _ := inst₂
        have h2 : inst₂.pMap 0 = 0 := pMap_zero (R := R) (p := p)
        exact h1.trans h2.symm
      smul_mem' := fun c {u} hu ↦ by
        have h := pMap_sub_pMap_smul inst₁ inst₂ c u
        rw [sub_eq_zero.mpr hu, smul_zero] at h
        exact sub_eq_zero.mp h }
  have hle : (⊤ : Submodule R L) ≤ eqSub := hs ▸ Submodule.span_le.mpr heq
  exact hle Submodule.mem_top

/-- Two restricted Lie algebra structures on `L` whose `p`-maps agree on a spanning set `s` are
equal. -/
theorem ext_of_eqOn_span_eq_top {inst₁ inst₂ : RestrictedLieAlgebra R p L} {s : Set L}
    (hs : Submodule.span R s = ⊤) (heq : Set.EqOn inst₁.pMap inst₂.pMap s) : inst₁ = inst₂ :=
  ext (pMap_eq_of_eqOn_span_eq_top inst₁ inst₂ hs heq)

/-- If two `p`-maps on `L` agree on a basis `b`, then they agree everywhere on `L`. -/
theorem pMap_eq_of_basis_eq {ι : Type*} (inst₁ inst₂ : RestrictedLieAlgebra R p L)
    (b : Module.Basis ι R L) (heq : ∀ i : ι, inst₁.pMap (b i) = inst₂.pMap (b i)) (x : L) :
    inst₁.pMap x = inst₂.pMap x :=
  pMap_eq_of_eqOn_span_eq_top inst₁ inst₂ b.span_eq (Set.forall_mem_range.mpr heq) x

/-- Two restricted Lie algebra structures on `L` whose `p`-maps agree on a basis `b` are equal. -/
theorem ext_of_basis_eq {ι : Type*} {inst₁ inst₂ : RestrictedLieAlgebra R p L}
    (b : Module.Basis ι R L) (heq : ∀ i : ι, inst₁.pMap (b i) = inst₂.pMap (b i)) :
    inst₁ = inst₂ :=
  ext (pMap_eq_of_basis_eq inst₁ inst₂ b heq)

/-- Any two restricted Lie algebra structures on a centerless Lie algebra are equal. -/
theorem ext_of_center_eq_bot (hc : LieAlgebra.center R L = ⊥)
    (inst₁ inst₂ : RestrictedLieAlgebra R p L) : inst₁ = inst₂ := by
  refine ext fun x ↦ sub_eq_zero.mp ?_
  have hmem := pMap_sub_pMap_mem_center inst₁ inst₂ x
  rwa [hc, LieSubmodule.mem_bot] at hmem

/-- A centerless Lie algebra admits at most one restricted Lie algebra structure. -/
theorem subsingleton_of_center_eq_bot (hc : LieAlgebra.center R L = ⊥) :
    Subsingleton (RestrictedLieAlgebra R p L) :=
  ⟨ext_of_center_eq_bot hc⟩

/-- A Lie algebra with faithful adjoint module admits at most one restricted Lie algebra
structure. -/
theorem subsingleton_of_isFaithful [LieModule.IsFaithful R L L] :
    Subsingleton (RestrictedLieAlgebra R p L) :=
  subsingleton_of_center_eq_bot (LieAlgebra.center_eq_bot R L)

end

end Uniqueness

section JacobsonBasisTheorem

section AdjointEquiv

private lemma iterate_lie_right_eq_ad_pow_local {R L : Type*} [CommRing R] {p : ℕ} [CharP R p]
    [Fact p.Prime] [LieRing L] [LieAlgebra R L] (x y : L) :
    (fun z ↦ ⁅z, y⁆)^[p] x = -((LieAlgebra.ad R L y ^ p) x) := by
  have hiter : ∀ m : ℕ, (fun z ↦ ⁅z, y⁆)^[m] x = (-1 : R) ^ m • (LieAlgebra.ad R L y ^ m) x :=
    fun m ↦ by induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, smul_lie, ← lie_skew _ y, ← LieAlgebra.ad_apply R]
      conv_rhs => rw [pow_succ' (-1 : R), pow_succ' (LieAlgebra.ad R L y), mul_apply_eq_comp]
      rw [← neg_one_smul R ((LieAlgebra.ad R L y) (((LieAlgebra.ad R L y ^ m) x))),
        smul_comm ((-1 : R) ^ m), smul_smul]
  rw [hiter p]
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · rw [neg_one_sq, one_smul]
    exact eq_neg_of_add_eq_zero_left
      (TauCeti.add_self_eq_zero_of_charTwo R ((LieAlgebra.ad R L y ^ 2) x))
  · rw [Odd.neg_one_pow hodd, neg_one_smul]

/-- Equivalence between the adjoint power equation `LieAlgebra.ad R L y = LieAlgebra.ad R L x ^ p`
and the `p`-fold bracket condition `∀ z, ⁅z, y⁆ = (fun w ↦ ⁅w, x⁆)^[p] z`. -/
theorem ad_eq_ad_pow_iff_lie_eq_iterate {R : Type*} {p : ℕ} {L : Type*} [CommRing R]
    [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L] (x y : L) :
    LieAlgebra.ad R L y = LieAlgebra.ad R L x ^ p ↔ ∀ z : L, ⁅z, y⁆ = (fun w ↦ ⁅w, x⁆)^[p] z := by
  constructor
  · intro had z
    rw [← lie_skew z y, ← LieAlgebra.ad_apply R, had, iterate_lie_right_eq_ad_pow_local (R := R)]
  · intro hlie
    ext z
    rw [LieAlgebra.ad_apply, ← neg_inj, lie_skew, hlie z,
      iterate_lie_right_eq_ad_pow_local (R := R)]

/-- Evaluation equivalence for `LieAlgebra.ad R L y = LieAlgebra.ad R L x ^ p`. -/
theorem ad_eq_ad_pow_iff_apply {R : Type*} {p : ℕ} {L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (x y : L) :
    LieAlgebra.ad R L y = LieAlgebra.ad R L x ^ p ↔
      ∀ z : L, ⁅y, z⁆ = (LieAlgebra.ad R L x ^ p) z :=
  ⟨fun h z ↦ by rw [← LieAlgebra.ad_apply R, h], fun h ↦ LinearMap.ext h⟩

end AdjointEquiv

section EnvelopingProof

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma iterate_lie_map_hom {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (φ : L₁ →ₗ⁅R⁆ L₂) (x : L₁) :
    ∀ (m : ℕ) (z : L₁), (fun w ↦ ⁅w, φ x⁆)^[m] (φ z) = φ ((fun w ↦ ⁅w, x⁆)^[m] z)
  | 0, _ => rfl
  | m + 1, z => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_lie_map_hom φ x m z, ← φ.map_lie]

private lemma basis_center_diff_mem_center {R : Type*} {p : ℕ} {L : Type*} {ι : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) (i : ι) :
    UniversalEnvelopingAlgebra.ι R (b i) ^ p - UniversalEnvelopingAlgebra.ι R (y i) ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R L) := by
  let U := UniversalEnvelopingAlgebra R L
  let ιL : L →ₗ⁅R⁆ U := UniversalEnvelopingAlgebra.ι R
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
  intro x
  have hyx := LinearMap.congr_fun (hy i) x
  rw [LieAlgebra.ad_apply] at hyx
  rw [sub_lie, ← LieHom.map_lie ιL (y i) x, hyx]
  let _ := RestrictedLieAlgebra.ofAssociative R p U
  have hp1 : ⁅ιL (b i) ^ p, ιL x⁆ = (LieAlgebra.ad R U (ιL (b i)) ^ p) (ιL x) :=
    pMap_lie (R := R) (p := p) (ιL (b i)) (ιL x)
  rw [hp1, TauCeti.UniversalEnvelopingAlgebra.ad_ι_pow_apply_ι, sub_self]

private lemma exists_pMap_of_basis_aux {R : Type*} {p : ℕ} {L : Type*} {ι : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) :
    ∃ f : L → L,
      (∀ i : ι, f (b i) = y i) ∧
        (∀ (c : R) (x : L), f (c • x) = c ^ p • f x) ∧
        (∀ x w : L, ⁅x, f w⁆ = (fun z ↦ ⁅z, w⁆)^[p] x) ∧
        (∀ x w : L, f (x + w) = f x + f w + LieAlgebra.jacobsonSum L p x w) := by
  classical
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : Module.Free R L := Module.Free.of_basis b
  let U := UniversalEnvelopingAlgebra R L
  let ιL : L →ₗ⁅R⁆ U := UniversalEnvelopingAlgebra.ι R
  have hι_inj : Function.Injective (ιL : L → U) :=
    TauCeti.UniversalEnvelopingAlgebra.ι_injective R L
  let z : ι → U := fun i ↦ ιL (b i) ^ p - ιL (y i)
  have hz_center : ∀ i : ι, z i ∈ Subalgebra.center R U :=
    basis_center_diff_mem_center b y hy
  let g : L → U := fun x ↦ (b.repr x).sum (fun i r ↦ r ^ p • z i)
  have hg_center : ∀ x : L, g x ∈ Subalgebra.center R U := fun x ↦
    Subalgebra.sum_mem (Subalgebra.center R U) fun i _ ↦
      Subalgebra.smul_mem (Subalgebra.center R U) (hz_center i) ((b.repr x i) ^ p)
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_add : ∀ u v : L, g (u + v) = g u + g v := fun u v ↦ by
    simp only [g, map_add]
    exact Finsupp.sum_add_index' (fun i ↦ by rw [zero_pow hp_ne, zero_smul])
      (fun i a c ↦ by rw [add_pow_char, add_smul])
  have hg_smul : ∀ (c : R) (x : L), g (c • x) = c ^ p • g x := fun c x ↦ by
    simp only [g, map_smul]
    rw [Finsupp.sum_smul_index' (fun i ↦ by rw [zero_pow hp_ne, zero_smul]), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [smul_eq_mul, mul_pow, smul_smul]
  have hg_basis : ∀ i : ι, g (b i) = z i := fun i ↦ by
    simp only [g, b.repr_self]
    rw [Finsupp.sum_single_index (by simp [hp_ne]), one_pow, one_smul]
  let Ψ : L → U := fun x ↦ ιL x ^ p - g x
  have hΨ_zero : Ψ 0 = ιL 0 := by simp [Ψ, hg_zero, hp_ne]
  have hΨ_basis : ∀ i : ι, Ψ (b i) = ιL (y i) := fun i ↦ by
    simp only [Ψ, hg_basis, z]
    abel
  have hΨ_smul : ∀ (c : R) (x : L), Ψ (c • x) = c ^ p • Ψ x := fun c x ↦ by
    simp only [Ψ, map_smul, smul_pow, hg_smul, smul_sub]
  have hΨ_add : ∀ u v : L, Ψ (u + v) = Ψ u + Ψ v + ιL (LieAlgebra.jacobsonSum L p u v) :=
    fun u v ↦ by
    have hexp := LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p) (ιL u) (ιL v)
    simp only [Ψ, map_add, hexp, hg_add, ← ιL.map_jacobsonSum p u v]
    abel
  let rangeSub : Submodule R L :=
    { carrier := { x : L | Ψ x ∈ Set.range (ιL : L → U) }
      zero_mem' := ⟨0, hΨ_zero.symm⟩
      add_mem' := fun {u v} ⟨u', hu'⟩ ⟨v', hv'⟩ ↦
        ⟨u' + v' + LieAlgebra.jacobsonSum L p u v, by
          simp only [map_add, hu', hv', hΨ_add]⟩
      smul_mem' := fun c {x} ⟨x', hx'⟩ ↦
        ⟨c ^ p • x', by simp only [map_smul, hx', hΨ_smul]⟩ }
  have hrange : ∀ x : L, ∃ x' : L, ιL x' = Ψ x := fun x ↦ by
    have htop : (⊤ : Submodule R L) ≤ rangeSub :=
      b.span_eq ▸ Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨y i, (hΨ_basis i).symm⟩)
    exact htop Submodule.mem_top
  let f : L → L := fun x ↦ Classical.choose (hrange x)
  have hf : ∀ x : L, ιL (f x) = Ψ x := fun x ↦ Classical.choose_spec (hrange x)
  refine ⟨f, fun i ↦ hι_inj ((hf (b i)).trans (hΨ_basis i)),
    fun c x ↦ hι_inj (by rw [hf, hΨ_smul, map_smul, hf]),
    fun x w ↦ hι_inj ?_,
    fun x w ↦ hι_inj (by rw [hf, hΨ_add, map_add, map_add, hf, hf])⟩
  have hcent' : ⁅g w, ιL x⁆ = 0 :=
    (TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι R L).mp (hg_center w) x
  have hcent : ⁅ιL x, g w⁆ = 0 := by rw [← lie_skew, hcent', neg_zero]
  let _ := RestrictedLieAlgebra.ofAssociative R p U
  have hassoc : ⁅ιL x, ιL w ^ p⁆ = (fun z ↦ ⁅z, ιL w⁆)^[p] (ιL x) :=
    lie_pMap (R := R) (p := p) (ιL x) (ιL w)
  rw [ιL.map_lie, hf, show Ψ w = ιL w ^ p - g w from rfl, lie_sub, hcent, sub_zero, hassoc,
    iterate_lie_map_hom ιL w p x]

end EnvelopingProof

/-- **Jacobson's basis theorem** (function form): given a basis `b : Module.Basis ι R L` and
elements `y : ι → L` satisfying `LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p`, there
exists a unique `p`-map `f : L → L` on `L` extending `b i ↦ y i`. -/
theorem existsUnique_pMap_of_basis {R : Type*} {p : ℕ} {L : Type*} {ι : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) :
    ∃! f : L → L,
      (∀ i : ι, f (b i) = y i) ∧
        (∀ (c : R) (x : L), f (c • x) = c ^ p • f x) ∧
        (∀ x w : L, ⁅x, f w⁆ = (fun z ↦ ⁅z, w⁆)^[p] x) ∧
        (∀ x w : L, f (x + w) = f x + f w + LieAlgebra.jacobsonSum L p x w) := by
  obtain ⟨f, hf_b, hf_smul, hf_lie, hf_add⟩ := exists_pMap_of_basis_aux b y hy
  refine ⟨f, ⟨hf_b, hf_smul, hf_lie, hf_add⟩, ?_⟩
  rintro g ⟨hg_b, hg_smul, hg_lie, hg_add⟩
  let instF : RestrictedLieAlgebra R p L :=
    ofPMap R p L f hf_smul
      (fun w ↦ (ad_eq_ad_pow_iff_lie_eq_iterate w (f w)).mpr (fun x ↦ hf_lie x w)) hf_add
  let instG : RestrictedLieAlgebra R p L :=
    ofPMap R p L g hg_smul
      (fun w ↦ (ad_eq_ad_pow_iff_lie_eq_iterate w (g w)).mpr (fun x ↦ hg_lie x w)) hg_add
  exact funext (pMap_eq_of_basis_eq instG instF b fun i ↦ (hg_b i).trans (hf_b i).symm)

/-- Construct the unique `RestrictedLieAlgebra R p L` structure extending `b i ↦ y i` from
`∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p`. -/
@[expose, instance_reducible]
noncomputable def ofBasis (R : Type*) (p : ℕ) (L : Type*) {ι : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) :
    RestrictedLieAlgebra R p L :=
  let h := (existsUnique_pMap_of_basis b y hy).exists
  let hspec := Classical.choose_spec h
  ofPMap R p L (Classical.choose h) hspec.2.1
    (fun w ↦ (ad_eq_ad_pow_iff_lie_eq_iterate w _).mpr (fun x ↦ hspec.2.2.1 x w)) hspec.2.2.2

/-- On a basis vector `b i`, the `p`-map of `RestrictedLieAlgebra.ofBasis` evaluates to `y i`. -/
theorem pMap_ofBasis_apply {R : Type*} {p : ℕ} {L : Type*} {ι : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) (i : ι) :
    (ofBasis R p L b y hy).pMap (b i) = y i :=
  (Classical.choose_spec (existsUnique_pMap_of_basis b y hy).exists).1 i

/-- Any `RestrictedLieAlgebra R p L` structure whose `p`-map sends `b i` to `y i` equals
`RestrictedLieAlgebra.ofBasis R p L b y hy`. -/
theorem eq_ofBasis_of_basis_eq {R : Type*} {p : ℕ} {L : Type*} {ι : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p)
    (inst : RestrictedLieAlgebra R p L) (h : ∀ i : ι, inst.pMap (b i) = y i) :
    inst = ofBasis R p L b y hy :=
  ext_of_basis_eq b fun i ↦ (h i).trans (pMap_ofBasis_apply b y hy i).symm

/-- **Jacobson's basis theorem** (structure form): there exists a unique
`RestrictedLieAlgebra R p L` structure on `L` sending each basis vector `b i` to `y i`. -/
theorem existsUnique_of_basis {R : Type*} {p : ℕ} {L : Type*} {ι : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) :
    ∃! inst : RestrictedLieAlgebra R p L, ∀ i : ι, inst.pMap (b i) = y i :=
  ⟨ofBasis R p L b y hy, pMap_ofBasis_apply b y hy,
    fun inst h ↦ eq_ofBasis_of_basis_eq b y hy inst h⟩

/-- Existence of a restricted Lie algebra structure from a basis whose adjoint `p`-th powers are
inner. -/
theorem nonempty_of_basis {R : Type*} {p : ℕ} {L : Type*} {ι : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) :
    Nonempty (RestrictedLieAlgebra R p L) :=
  ⟨ofBasis R p L b y hy⟩

/-- Variant of `RestrictedLieAlgebra.ofBasis` taking the iterated-bracket hypothesis
`∀ (i : ι) (x : L), ⁅x, y i⁆ = (fun z ↦ ⁅z, b i⁆)^[p] x`. -/
@[expose, instance_reducible]
noncomputable def ofBasisLie (R : Type*) (p : ℕ) (L : Type*) {ι : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (y : ι → L)
    (hy : ∀ (i : ι) (x : L), ⁅x, y i⁆ = (fun z ↦ ⁅z, b i⁆)^[p] x) :
    RestrictedLieAlgebra R p L :=
  ofBasis R p L b y fun i ↦ (ad_eq_ad_pow_iff_lie_eq_iterate (b i) (y i)).mpr (hy i)

/-- Evaluation of `RestrictedLieAlgebra.ofBasisLie` on a basis vector. -/
theorem pMap_ofBasisLie_apply {R : Type*} {p : ℕ} {L : Type*} {ι : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (y : ι → L)
    (hy : ∀ (i : ι) (x : L), ⁅x, y i⁆ = (fun z ↦ ⁅z, b i⁆)^[p] x) (i : ι) :
    (ofBasisLie R p L b y hy).pMap (b i) = y i :=
  pMap_ofBasis_apply b y _ i

end JacobsonBasisTheorem

section CohomologicalRestrictability

open TauCeti.LieModule.Cohomology

/-- In prime characteristic `p`, the `p`-th power of the adjoint map `LieAlgebra.ad R L x` is a
Lie derivation of `L`, i.e., a `1`-cocycle in `TauCeti.LieModule.Cohomology.oneCocycle R L L`. -/
@[simp]
theorem ad_pow_mem_oneCocycle {R : Type*} {p : ℕ} {L : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] [LieRing L] [LieAlgebra R L] (x : L) :
    (LieAlgebra.ad R L x ^ p : _root_.LieModule.Cohomology.oneCochain R L L) ∈
      oneCocycle R L L := by
  have : ExpChar R p := ExpChar.prime Fact.out
  have hder : (LieAlgebra.ad R L x) ^ p ∈ TauCeti.derivationLieAlgebra R (CommutatorRing L) :=
    TauCeti.pow_expChar_mem_derivationLieAlgebra p
      (TauCeti.ad_mem_derivationLieAlgebra_commutatorRing x)
  rw [mem_oneCocycle_iff]
  exact TauCeti.mem_derivationLieAlgebra_commutatorRing_iff_apply_lie_eq_sub.mp hder

/-- Over a commutative ring `R` of prime characteristic `p`, a Lie algebra `L` with an `R`-basis
`b : Module.Basis ι R L` admits a restricted Lie algebra structure if and only if the cohomology
class of `LieAlgebra.ad R L (b i) ^ p` in `H¹(L, L)` vanishes for every `i : ι`. -/
theorem nonempty_iff_forall_basis_firstCohomologyMk_eq_zero {R : Type*} {p : ℕ} {L : Type*}
    {ι : Type*} [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) :
    Nonempty (RestrictedLieAlgebra R p L) ↔
      ∀ i : ι,
        firstCohomologyMk R L L
          ⟨LieAlgebra.ad R L (b i) ^ p, ad_pow_mem_oneCocycle (b i)⟩ = 0 := by
  constructor
  · rintro ⟨inst⟩ i
    rw [firstCohomologyMk_eq_zero_iff]
    refine ⟨-(inst.pMap (b i)), Subtype.ext (LinearMap.ext fun x ↦ ?_)⟩
    rw [d₀₁Cocycle_coe, d₀₁_apply, lie_neg, ← lie_skew, neg_neg]
    dsimp only
    let _ := inst
    rw [← LieAlgebra.ad_apply R, ad_pMap (R := R) (p := p)]
  · intro hzero
    have hex : ∀ i : ι, ∃ y : L, LieAlgebra.ad R L y = LieAlgebra.ad R L (b i) ^ p := fun i ↦ by
      obtain ⟨m, hm⟩ := (firstCohomologyMk_eq_zero_iff R L L _).mp (hzero i)
      refine ⟨-m, LinearMap.ext fun x ↦ ?_⟩
      have hx := congrArg (fun c : oneCocycle R L L ↦ c.1 x) hm
      rw [d₀₁Cocycle_coe, d₀₁_apply] at hx
      dsimp only at hx
      rw [LieAlgebra.ad_apply, neg_lie, ← lie_skew, neg_neg, hx]
    exact nonempty_of_basis b (fun i ↦ Classical.choose (hex i))
      (fun i ↦ Classical.choose_spec (hex i))

/-- **Cohomological restrictability criterion (basis form over a commutative ring)**: if `L` has
an `R`-basis `b : Module.Basis ι R L` and `H¹(L, L) = 0`, then `L` admits a restricted Lie algebra
structure. -/
theorem nonempty_restrictedLieAlgebra_of_basis_of_subsingleton_firstCohomology
    {R : Type*} {p : ℕ} {L : Type*} {ι : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L] (b : Module.Basis ι R L)
    (h : Subsingleton (firstCohomology R L L)) :
    Nonempty (RestrictedLieAlgebra R p L) :=
  (nonempty_iff_forall_basis_firstCohomologyMk_eq_zero b).mpr fun _ ↦ h.elim _ 0

/-- **Cohomological restrictability criterion (free-module form over a commutative ring)**: if `L`
is free over `R` and `H¹(L, L) = 0`, then `L` admits a restricted Lie algebra structure. -/
theorem nonempty_restrictedLieAlgebra_of_free_of_subsingleton_firstCohomology
    {R : Type*} {p : ℕ} {L : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L] [Module.Free R L]
    (h : Subsingleton (firstCohomology R L L)) :
    Nonempty (RestrictedLieAlgebra R p L) :=
  nonempty_restrictedLieAlgebra_of_basis_of_subsingleton_firstCohomology
    (Module.Free.chooseBasis R L) h

/-- **Cohomological restrictability criterion (field form)**: every Lie algebra `L` over a field
`K` of prime characteristic `p` with `H¹(L, L) = 0` admits a restricted Lie algebra structure. -/
theorem nonempty_restrictedLieAlgebra_of_subsingleton_firstCohomology
    {K : Type*} {p : ℕ} {L : Type*} [Field K] [CharP K p] [Fact p.Prime]
    [LieRing L] [LieAlgebra K L] (h : Subsingleton (firstCohomology K L L)) :
    Nonempty (RestrictedLieAlgebra K p L) :=
  nonempty_restrictedLieAlgebra_of_basis_of_subsingleton_firstCohomology
    (Module.Basis.ofVectorSpace K L) h

end CohomologicalRestrictability

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

private def affOneSubalgebra (p : ℕ) :
    LieSubalgebra (ZMod p) (Module.End (ZMod p) (ZMod p × ZMod p)) where
  carrier := { f | ∀ v : ZMod p × ZMod p, (f v).2 = 0 }
  add_mem' hf hg v := by simp [hf v, hg v]
  zero_mem' _ := rfl
  smul_mem' c f hf v := by simp [hf v]
  lie_mem' {f g} hf hg v := by
    change (f (g v) - g (f v)).2 = 0
    simp [hf (g v), hg (f v)]

private def affH (p : ℕ) : affOneSubalgebra p :=
  ⟨{ toFun := fun v ↦ (v.1, 0), map_add' := fun _ _ ↦ by ext <;> simp,
     map_smul' := fun _ _ ↦ by ext <;> simp }, fun _ ↦ rfl⟩

private def affX (p : ℕ) : affOneSubalgebra p :=
  ⟨{ toFun := fun v ↦ (v.2, 0), map_add' := fun _ _ ↦ by ext <;> simp,
     map_smul' := fun _ _ ↦ by ext <;> simp }, fun _ ↦ rfl⟩

private lemma aff_bracket_hx (p : ℕ) : ⁅affH p, affX p⁆ = affX p := by
  apply Subtype.ext; apply LinearMap.ext; rintro ⟨a, b⟩
  change (affH p).1 ((affX p).1 (a, b)) - (affX p).1 ((affH p).1 (a, b)) = (affX p).1 (a, b)
  simp [affH, affX]

private lemma aff_eq_smul_add_smul (p : ℕ) (u : affOneSubalgebra p) :
    u = (u.1 (1, 0)).1 • affH p + (u.1 (0, 1)).1 • affX p := by
  apply Subtype.ext; apply LinearMap.ext; rintro ⟨a, b⟩
  have hv : (a, b) = a • ((1 : ZMod p), 0) + b • (0, (1 : ZMod p)) := by ext <;> simp
  have h1 : (u.1 (1, 0)).2 = 0 := u.2 (1, 0)
  have h2 : (u.1 (0, 1)).2 = 0 := u.2 (0, 1)
  have hu : u.1 (a, b) = a • u.1 (1, 0) + b • u.1 (0, 1) := by
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
  rw [hu]
  ext <;> simp [affH, affX, h1, h2, mul_comm]

private lemma aff_lie_smul (p : ℕ) [Fact p.Prime] (c : ZMod p) (x y : affOneSubalgebra p) :
    ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  calc ⁅x, c • y⁆ = ⁅x, (c.val : ZMod p) • y⁆ := by rw [ZMod.natCast_zmod_val]
    _ = ⁅x, c.val • y⁆ := by rw [Nat.cast_smul_eq_nsmul]
    _ = c.val • ⁅x, y⁆ := lie_nsmul _ _ _
    _ = c • ⁅x, y⁆ := by rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

private lemma aff_smul_lie (p : ℕ) [Fact p.Prime] (c : ZMod p) (x y : affOneSubalgebra p) :
    ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  rw [← lie_skew (c • x) y, aff_lie_smul, ← smul_neg, lie_skew x y]

attribute [-instance] AddSubgroupClass.instZModModule in
private noncomputable def affBasis (p : ℕ) :
    Module.Basis (Fin 2) (ZMod p) (affOneSubalgebra p) :=
  Module.Basis.ofEquivFun
    { toFun := fun u ↦ ![(u.1 (1, 0)).1, (u.1 (0, 1)).1]
      invFun := fun c ↦ c 0 • affH p + c 1 • affX p
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp
      left_inv := fun u ↦ by
        apply Subtype.ext; apply LinearMap.ext; rintro ⟨a, b⟩
        have hv : (a, b) = a • ((1 : ZMod p), 0) + b • (0, (1 : ZMod p)) := by ext <;> simp
        have h1 : (u.1 (1, 0)).2 = 0 := u.2 (1, 0)
        have h2 : (u.1 (0, 1)).2 = 0 := u.2 (0, 1)
        have hu : u.1 (a, b) = a • u.1 (1, 0) + b • u.1 (0, 1) := by
          conv_lhs => rw [hv, map_add, map_smul, map_smul]
        change ((u.1 (1, 0)).1 • (affH p).1 + (u.1 (0, 1)).1 • (affX p).1) (a, b) = u.1 (a, b)
        rw [hu]
        ext <;> simp [affH, affX, h1, h2, mul_comm]
      right_inv := fun c ↦ by ext i; fin_cases i <;> simp [affH, affX] }

private lemma zmod_smul_eq_val_nsmul {p : ℕ} [NeZero p] {L : Type*} [AddCommGroup L]
    [Module (ZMod p) L] (c : ZMod p) (x : L) : c • x = c.val • x := by
  calc c • x = (c.val : ZMod p) • x := by rw [ZMod.natCast_zmod_val]
    _ = c.val • x := Nat.cast_smul_eq_nsmul (ZMod p) c.val x

private lemma subsingleton_firstCohomology_zmod_lieAlgebra {p : ℕ} [Fact p.Prime]
    {L : Type*} [LieRing L] [LieAlgebra (ZMod p) L] {m₁ : Module (ZMod p) L}
    {lm₁ : @LieModule (ZMod p) L L _ _ _ _ m₁ _}
    (h : @Subsingleton
      (@TauCeti.LieModule.Cohomology.firstCohomology (ZMod p) _ L _ _ L _ m₁ _ lm₁)) :
    Subsingleton (TauCeti.LieModule.Cohomology.firstCohomology (ZMod p) L L) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [TauCeti.LieModule.Cohomology.subsingleton_firstCohomology_iff]
  intro f
  let f' : @TauCeti.LieModule.Cohomology.oneCocycle (ZMod p) _ L _ _ L _ m₁ _ lm₁ :=
    ⟨@LinearMap.mk (ZMod p) (ZMod p) _ _ (RingHom.id _) L L _ _ LieAlgebra.toModule m₁
        { toFun := f.1
          map_add' := f.1.map_add' }
        (fun c x ↦ by
          dsimp only [RingHom.id_apply]
          rw [@zmod_smul_eq_val_nsmul p _ L _ LieAlgebra.toModule c x,
            @zmod_smul_eq_val_nsmul p _ L _ m₁ c (f.1 x), map_nsmul]),
      (@TauCeti.LieModule.Cohomology.mem_oneCocycle_iff (ZMod p) _ L _ _ L _ m₁ _ lm₁ _).mpr
        (TauCeti.LieModule.Cohomology.oneCocycle_apply_lie (ZMod p) L L f)⟩
  obtain ⟨m, hm⟩ :=
    (@TauCeti.LieModule.Cohomology.subsingleton_firstCohomology_iff
      (ZMod p) _ L _ _ L _ m₁ _ lm₁).mp h f'
  refine ⟨m, Subtype.ext (DFunLike.ext _ _ fun x ↦ ?_)⟩
  exact congrArg (fun c :
    @TauCeti.LieModule.Cohomology.oneCocycle (ZMod p) _ L _ _ L _ m₁ _ lm₁ ↦ c.1 x) hm

private lemma aff_center_eq_bot (p : ℕ) [Fact p.Prime] :
    LieAlgebra.center (ZMod p) (affOneSubalgebra p) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [LieModule.mem_maxTrivSubmodule] at hz
  rw [aff_eq_smul_add_smul p z] at hz ⊢
  have hzx : ⁅(z.1 (1, 0)).1 • affH p + (z.1 (0, 1)).1 • affX p, affX p⁆ = 0 := by
    rw [← lie_skew]; exact neg_eq_zero.mpr (hz (affX p))
  rw [add_lie, aff_smul_lie, aff_smul_lie, aff_bracket_hx, lie_self, smul_zero, add_zero] at hzx
  have hzh : ⁅(z.1 (1, 0)).1 • affH p + (z.1 (0, 1)).1 • affX p, affH p⁆ = 0 := by
    rw [← lie_skew]; exact neg_eq_zero.mpr (hz (affH p))
  rw [add_lie, aff_smul_lie, aff_smul_lie, lie_self, smul_zero, zero_add,
    ← lie_skew (affX p) (affH p), aff_bracket_hx, smul_neg] at hzh
  have ha : (z.1 (1, 0)).1 = 0 := by
    simpa [affX] using congrArg (fun u : affOneSubalgebra p ↦ (u.1 (0, 1)).1) hzx
  have hb : (z.1 (0, 1)).1 = 0 := by
    have h1 := congrArg (fun u : affOneSubalgebra p ↦ (u.1 (0, 1)).1) hzh
    exact neg_eq_zero.mp (by simpa [affX] using h1)
  rw [ha, hb, zero_smul, zero_smul, add_zero]
  exact LieSubmodule.zero_mem _

private lemma aff_combo_apply_10 (p : ℕ) (a b : ZMod p) :
    ((a • affH p + b • affX p).1 (1, 0)).1 = a := by
  simp [affH, affX]

private lemma aff_combo_apply_01 (p : ℕ) (a b : ZMod p) :
    ((a • affH p + b • affX p).1 (0, 1)).1 = b := by
  simp [affH, affX]

private lemma aff_smul_X_apply_10 (p : ℕ) (c : ZMod p) :
    ((c • affX p).1 (1, 0)).1 = 0 := by
  simp [affX]

private lemma aff_smul_X_apply_01 (p : ℕ) (c : ZMod p) :
    ((c • affX p).1 (0, 1)).1 = c := by
  simp [affX]

private lemma aff_coboundary_of_eq (p : ℕ) [Fact p.Prime]
    (D : affOneSubalgebra p →+ affOneSubalgebra p) (a₁ b₁ a₂ b₂ : ZMod p)
    (hDh : D (affH p) = a₁ • affH p + b₁ • affX p)
    (hDx : D (affX p) = a₂ • affH p + b₂ • affX p)
    (ha₁ : a₁ = 0) (ha₂ : a₂ = 0) (u : affOneSubalgebra p) :
    ⁅u, (-b₂) • affH p + b₁ • affX p⁆ = D u := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hD_smul : ∀ (c : ZMod p) (x : affOneSubalgebra p), D (c • x) = c • D x := fun c x ↦ by
    rw [zmod_smul_eq_val_nsmul c x, zmod_smul_eq_val_nsmul c (D x), D.map_nsmul]
  have hmH : ⁅affH p, (-b₂) • affH p + b₁ • affX p⁆ = D (affH p) := by
    rw [lie_add, aff_lie_smul, aff_lie_smul, lie_self, smul_zero, zero_add, aff_bracket_hx,
      hDh, ha₁, zero_smul, zero_add]
  have hmX : ⁅affX p, (-b₂) • affH p + b₁ • affX p⁆ = D (affX p) := by
    rw [lie_add, aff_lie_smul, aff_lie_smul, lie_self, smul_zero, add_zero,
      ← lie_skew (affX p) (affH p), aff_bracket_hx, smul_neg, neg_smul, neg_neg,
      hDx, ha₂, zero_smul, zero_add]
  have hD_add := D.map_add ((u.1 (1, 0)).1 • affH p) ((u.1 (0, 1)).1 • affX p)
  rw [aff_eq_smul_add_smul p u, add_lie, aff_smul_lie, aff_smul_lie, hmH, hmX, hD_add,
    hD_smul, hD_smul]

private lemma aff_cocycle_eq (p : ℕ) [Fact p.Prime] (a₁ b₁ a₂ b₂ : ZMod p)
    (hcoc : a₂ • affH p + b₂ • affX p =
      ⁅affH p, a₂ • affH p + b₂ • affX p⁆ - ⁅affX p, a₁ • affH p + b₁ • affX p⁆) :
    a₁ = 0 ∧ a₂ = 0 := by
  have hrhs : ⁅affH p, a₂ • affH p + b₂ • affX p⁆ - ⁅affX p, a₁ • affH p + b₁ • affX p⁆ =
      (a₁ + b₂) • affX p := by
    rw [lie_add, aff_lie_smul, aff_lie_smul, lie_self, smul_zero, zero_add, aff_bracket_hx,
      lie_add, aff_lie_smul, aff_lie_smul, lie_self, smul_zero, add_zero,
      ← lie_skew (affX p) (affH p), aff_bracket_hx, smul_neg, sub_neg_eq_add,
      ← add_smul, add_comm b₂ a₁]
  have heq : a₂ • affH p + b₂ • affX p = (a₁ + b₂) • affX p := hcoc.trans hrhs
  have ha₂ : a₂ = 0 := by
    have h1 := congrArg (fun u : affOneSubalgebra p ↦ (u.1 (1, 0)).1) heq
    rw [aff_combo_apply_10, aff_smul_X_apply_10] at h1
    exact h1
  have ha₁ : a₁ = 0 := by
    have h1 := congrArg (fun u : affOneSubalgebra p ↦ (u.1 (0, 1)).1) heq
    rw [aff_combo_apply_01, aff_smul_X_apply_01] at h1
    exact add_eq_right.mp h1.symm
  exact ⟨ha₁, ha₂⟩

private lemma aff_subsingleton_firstCohomology (p : ℕ) [Fact p.Prime] :
    Subsingleton (TauCeti.LieModule.Cohomology.firstCohomology (ZMod p)
      (affOneSubalgebra p) (affOneSubalgebra p)) := by
  rw [TauCeti.LieModule.Cohomology.subsingleton_firstCohomology_iff]
  intro D
  let a₁ : ZMod p := ((D.1 (affH p)).1 (1, 0)).1
  let b₁ : ZMod p := ((D.1 (affH p)).1 (0, 1)).1
  let a₂ : ZMod p := ((D.1 (affX p)).1 (1, 0)).1
  let b₂ : ZMod p := ((D.1 (affX p)).1 (0, 1)).1
  have hDh : D.1 (affH p) = a₁ • affH p + b₁ • affX p := aff_eq_smul_add_smul p (D.1 (affH p))
  have hDx : D.1 (affX p) = a₂ • affH p + b₂ • affX p := aff_eq_smul_add_smul p (D.1 (affX p))
  have hcoc := TauCeti.LieModule.Cohomology.oneCocycle_apply_lie
    (ZMod p) (affOneSubalgebra p) (affOneSubalgebra p) D (affH p) (affX p)
  rw [aff_bracket_hx, hDx, hDh] at hcoc
  obtain ⟨ha₁, ha₂⟩ := aff_cocycle_eq p a₁ b₁ a₂ b₂ hcoc
  refine ⟨(-b₂) • affH p + b₁ • affX p, Subtype.ext (DFunLike.ext _ _ fun u ↦ ?_)⟩
  rw [TauCeti.LieModule.Cohomology.d₀₁Cocycle_coe, TauCeti.LieModule.Cohomology.d₀₁_apply]
  exact aff_coboundary_of_eq p D.1.toAddMonoidHom a₁ b₁ a₂ b₂ hDh hDx ha₁ ha₂ u

/-- Non-vacuity witness for `nonempty_restrictedLieAlgebra_of_subsingleton_firstCohomology`,
`existsUnique_pMap_of_basis`, and `ext_of_center_eq_bot`: for every prime `p`, the non-abelian
2-dimensional affine Lie algebra `aff(1, ZMod p)` (embedded as a `LieSubalgebra` of
`Module.End (ZMod p) (ZMod p × ZMod p)`) is nontrivial, non-abelian, centerless, satisfies
`H¹(L, L) = 0`, and therefore admits a unique restricted Lie algebra structure. -/
theorem exists_nonabelian_twoDim_firstCohomology_witness (p : ℕ) [Fact p.Prime] :
    ∃ L : LieSubalgebra (ZMod p) (Module.End (ZMod p) (ZMod p × ZMod p)),
      Nontrivial L ∧ ¬ IsLieAbelian L ∧ LieAlgebra.center (ZMod p) L = ⊥ ∧
        Subsingleton (TauCeti.LieModule.Cohomology.firstCohomology (ZMod p) L L) ∧
        Nonempty (RestrictedLieAlgebra (ZMod p) p L) ∧
        Subsingleton (RestrictedLieAlgebra (ZMod p) p L) := by
  have hh_ne : affH p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : affOneSubalgebra p ↦ (u.1 (1, 0)).1) h0
    simp [affH] at h1
  have hx_ne : affX p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : affOneSubalgebra p ↦ (u.1 (0, 1)).1) h0
    simp [affX] at h1
  have hnonab : ¬ IsLieAbelian (affOneSubalgebra p) := fun hab ↦
    hx_ne ((aff_bracket_hx p).symm.trans
      (trivial_lie_zero (affOneSubalgebra p) (affOneSubalgebra p) (affH p) (affX p)))
  exact ⟨affOneSubalgebra p, ⟨⟨affH p, 0, hh_ne⟩⟩, hnonab, aff_center_eq_bot p,
    aff_subsingleton_firstCohomology p,
    nonempty_restrictedLieAlgebra_of_basis_of_subsingleton_firstCohomology (affBasis p)
      (subsingleton_firstCohomology_zmod_lieAlgebra (aff_subsingleton_firstCohomology p)),
    subsingleton_of_center_eq_bot (aff_center_eq_bot p)⟩

/-- Separation witness for central differences (`ofAddCentral` and `pMap_sub_pMap_mem_center`):
on the abelian Lie algebra `ZMod p`, `ofAddCentral` constructs a second restricted structure
differing from `ofAbelian` by the Frobenius map `x ↦ x ^ p` in `LieAlgebra.center`. -/
theorem exists_distinct_central_pMap_witness (p : ℕ) [Fact p.Prime] :
    have _ : IsLieAbelian (ZMod p) := isMulCommutative_iff_isLieAbelian.mp inferInstance
    ∃ inst₁ inst₂ : RestrictedLieAlgebra (ZMod p) p (ZMod p),
      inst₁ ≠ inst₂ ∧
        (∀ x : ZMod p, inst₁.pMap x - inst₂.pMap x ∈ LieAlgebra.center (ZMod p) (ZMod p)) := by
  have _ : IsLieAbelian (ZMod p) := isMulCommutative_iff_isLieAbelian.mp inferInstance
  let inst₀ := ofAbelian (ZMod p) p (ZMod p)
  let inst₁ := ofAddCentral (ZMod p) p (ZMod p) inst₀ (fun x ↦ x ^ p)
    (fun x y ↦ add_pow_char x y p) (fun c x ↦ by rw [smul_eq_mul, mul_pow, smul_eq_mul])
    (fun x ↦ by
      rw [(LieAlgebra.isLieAbelian_iff_center_eq_top _ _).mp inferInstance]
      exact LieSubmodule.mem_top _)
  refine ⟨inst₁, inst₀, fun heq ↦ ?_, pMap_sub_pMap_mem_center inst₁ inst₀⟩
  have h1 := congrArg (fun inst : RestrictedLieAlgebra (ZMod p) p (ZMod p) ↦ inst.pMap 1) heq
  change inst₁.pMap 1 = inst₀.pMap 1 at h1
  rw [pMap_ofAddCentral_apply, pMap_ofAbelian, zero_add, one_pow] at h1
  exact one_ne_zero h1

private def nonRestrSubalgebra :
    LieSubalgebra (ZMod 2) (Module.End (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2)) where
  carrier :=
    { f | ∃ s α β : ZMod 2,
      ∀ a b c : ZMod 2, f (a, b, c) = (0, α * a + s * c, β * a + s * (b + c)) }
  add_mem' := by
    rintro f g ⟨s₁, α₁, β₁, hf⟩ ⟨s₂, α₂, β₂, hg⟩
    refine ⟨s₁ + s₂, α₁ + α₂, β₁ + β₂, fun a b c ↦ ?_⟩
    simp only [LinearMap.add_apply, hf, hg]; ext <;> simp <;> ring
  zero_mem' := ⟨0, 0, 0, fun _ _ _ ↦ by ext <;> simp⟩
  smul_mem' := by
    rintro r f ⟨s, α, β, hf⟩
    refine ⟨r * s, r * α, r * β, fun a b c ↦ ?_⟩
    simp only [LinearMap.smul_apply, hf]; ext <;> simp <;> ring
  lie_mem' := by
    rintro f g ⟨s₁, α₁, β₁, hf⟩ ⟨s₂, α₂, β₂, hg⟩
    refine ⟨0, s₁ * β₂ - s₂ * β₁, s₁ * (α₂ + β₂) - s₂ * (α₁ + β₁), fun a b c ↦ ?_⟩
    change f (g (a, b, c)) - g (f (a, b, c)) = _
    rw [hg a b c, hf 0 _ _, hf a b c, hg 0 _ _]
    ext
    · simp
    · simp only [Prod.snd_sub, Prod.fst_sub, mul_zero, zero_add]; ring
    · simp only [Prod.snd_sub, mul_zero, zero_add]; ring

private def nonRestrH : nonRestrSubalgebra :=
  ⟨{ toFun := fun v ↦ (0, v.2.2, v.2.1 + v.2.2)
     map_add' := fun _ _ ↦ by ext <;> simp; ring
     map_smul' := fun _ _ ↦ by ext <;> simp; ring },
   ⟨1, 0, 0, fun _ _ _ ↦ by ext <;> simp⟩⟩

private def nonRestrX₁ : nonRestrSubalgebra :=
  ⟨{ toFun := fun v ↦ (0, v.1, 0)
     map_add' := fun _ _ ↦ by ext <;> simp
     map_smul' := fun _ _ ↦ by ext <;> simp },
   ⟨0, 1, 0, fun _ _ _ ↦ by ext <;> simp⟩⟩

private def nonRestrX₂ : nonRestrSubalgebra :=
  ⟨{ toFun := fun v ↦ (0, 0, v.1)
     map_add' := fun _ _ ↦ by ext <;> simp
     map_smul' := fun _ _ ↦ by ext <;> simp },
   ⟨0, 0, 1, fun _ _ _ ↦ by ext <;> simp⟩⟩

attribute [-instance] AddSubgroupClass.instZModModule in
private noncomputable def nonRestrBasis : Module.Basis (Fin 3) (ZMod 2) nonRestrSubalgebra :=
  Module.Basis.ofEquivFun
    { toFun := fun u ↦ ![(u.1 (0, 0, 1)).2.1, (u.1 (1, 0, 0)).2.1, (u.1 (1, 0, 0)).2.2]
      invFun := fun c ↦ c 0 • nonRestrH + c 1 • nonRestrX₁ + c 2 • nonRestrX₂
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp
      left_inv := fun u ↦ by
        obtain ⟨s, α, β, hu⟩ := u.2
        apply Subtype.ext; apply LinearMap.ext; rintro ⟨a, b, c⟩
        change ((u.1 (0, 0, 1)).2.1 • nonRestrH.1 + (u.1 (1, 0, 0)).2.1 • nonRestrX₁.1 +
          (u.1 (1, 0, 0)).2.2 • nonRestrX₂.1) (a, b, c) = u.1 (a, b, c)
        rw [hu 0 0 1, hu 1 0 0, hu a b c]
        ext <;> simp [nonRestrH, nonRestrX₁, nonRestrX₂] <;> ring
      right_inv := fun c ↦ by
        ext i; fin_cases i <;> simp [nonRestrH, nonRestrX₁, nonRestrX₂] }

/-- Separation witness showing that not every finite-dimensional Lie algebra over `ZMod 2` is
restrictable (and hence `H¹(L, L) = 0` cannot hold in general): the 3-dimensional Lie algebra
generated by `h, x₁, x₂` with `[h, x₁] = x₂`, `[h, x₂] = x₁ + x₂`, `[x₁, x₂] = 0` over `ZMod 2`
admits no restricted structure and has nontrivial `H¹(L, L)`. -/
theorem exists_nonrestrictable_threeDim_zmodTwo_witness :
    ∃ L : LieSubalgebra (ZMod 2) (Module.End (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2)),
      Nontrivial L ∧ ¬ IsLieAbelian L ∧ IsEmpty (RestrictedLieAlgebra (ZMod 2) 2 L) ∧
        ¬ Subsingleton (TauCeti.LieModule.Cohomology.firstCohomology (ZMod 2) L L) := by
  let L := nonRestrSubalgebra
  have hx1_ne : nonRestrX₁ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun u : L ↦ (u.1 (1, 0, 0)).2.1) h0
    simp [nonRestrX₁] at h
  have hh_x1 : ⁅nonRestrH, nonRestrX₁⁆ = nonRestrX₂ := by
    apply Subtype.ext; apply LinearMap.ext; rintro ⟨a, b, c⟩
    change nonRestrH.1 (nonRestrX₁.1 (a, b, c)) - nonRestrX₁.1 (nonRestrH.1 (a, b, c)) =
      nonRestrX₂.1 (a, b, c)
    simp [nonRestrH, nonRestrX₁, nonRestrX₂]
  have hh_x2 : ⁅nonRestrH, nonRestrX₂⁆ = nonRestrX₁ + nonRestrX₂ := by
    apply Subtype.ext; apply LinearMap.ext; rintro ⟨a, b, c⟩
    change nonRestrH.1 (nonRestrX₂.1 (a, b, c)) - nonRestrX₂.1 (nonRestrH.1 (a, b, c)) =
      nonRestrX₁.1 (a, b, c) + nonRestrX₂.1 (a, b, c)
    simp [nonRestrH, nonRestrX₁, nonRestrX₂]
  have hnonab : ¬ IsLieAbelian L := fun _ ↦ by
    have h0 := trivial_lie_zero L L nonRestrH nonRestrX₁
    rw [hh_x1] at h0
    have h1 := congrArg (fun u : L ↦ (u.1 (1, 0, 0)).2.2) h0
    simp [nonRestrX₂] at h1
  have hempty : IsEmpty (RestrictedLieAlgebra (ZMod 2) 2 L) := ⟨fun inst ↦ by
    let _ := inst
    have had := LinearMap.congr_fun (ad_pMap (R := ZMod 2) (p := 2) nonRestrH) nonRestrX₁
    rw [LieAlgebra.ad_apply, sq, mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      hh_x1, hh_x2] at had
    obtain ⟨s, α, β, hp⟩ := (inst.pMap nonRestrH).2
    have hLHS : (⁅inst.pMap nonRestrH, nonRestrX₁⁆.1 (1, 0, 0)).2.1 = 0 := by
      change ((inst.pMap nonRestrH).1 (nonRestrX₁.1 (1, 0, 0)) -
        nonRestrX₁.1 ((inst.pMap nonRestrH).1 (1, 0, 0))).2.1 = 0
      rw [show nonRestrX₁.1 (1, 0, 0) = (0, 1, 0) from rfl, hp 0 1 0, hp 1 0 0]
      simp [nonRestrX₁]
    have hRHS : ((nonRestrX₁ + nonRestrX₂).1 (1, 0, 0)).2.1 = 1 := by
      simp [nonRestrX₁, nonRestrX₂]
    have hbad := congrArg (fun u : L ↦ (u.1 (1, 0, 0)).2.1) had
    rw [hLHS, hRHS] at hbad
    exact zero_ne_one hbad⟩
  refine ⟨L, ⟨⟨nonRestrX₁, 0, hx1_ne⟩⟩, hnonab, hempty, fun hh1 ↦ ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨inst⟩ := nonempty_restrictedLieAlgebra_of_basis_of_subsingleton_firstCohomology
    nonRestrBasis (subsingleton_firstCohomology_zmod_lieAlgebra hh1)
  exact hempty.false inst

end Witnesses

end RestrictedLieAlgebra
