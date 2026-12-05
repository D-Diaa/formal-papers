module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivariant Homology, P. A. Smith Mod-2 Inequality, Hopf–Lefschetz Trace, and Mazur Presentations
Finite-dimensional bounded chain complexes over a field, the Euler–Poincaré formula, the P. A.
Smith mod-2 Borel inequality and parity congruence for cellular `ℤ/2ℤ`-involutions (with the mod-2
acyclic fixed-point theorem), the Hopf–Lefschetz trace formula and fixed-point theorem on rational
homology disks, and perfect-abelianization characterization for symmetric balanced 2-generator
Mazur link-group presentations. All results are proved using standard Lean axioms.
-/

public section

namespace NumericalAnalysis.KantorovichLensMazur
universe u v

/-! ## Bounded Chain Complexes and the Euler–Poincaré Formula -/
/-- A bounded finite-dimensional chain complex over a field `K`, concentrated in degrees `0..N`. -/
structure BoundedChainComplex (K : Type v) [Field K] (N : ℕ) where
  /-- Chain vector space in degree `k`. -/
  chain : ℕ → Type u
  /-- Additive group structure on `chain k`. -/
  [instAddCommGroup : ∀ k, AddCommGroup (chain k)]
  /-- `K`-module structure on `chain k`. -/
  [instModule : ∀ k, Module K (chain k)]
  /-- Finite-dimensionality of `chain k`. -/
  [instFiniteDimensional : ∀ k, FiniteDimensional K (chain k)]
  /-- Boundary differential `C_{k+1} →ₗ[K] C_k`. -/
  diff : ∀ k, chain (k + 1) →ₗ[K] chain k
  /-- Consecutive differentials compose to zero. -/
  diff_comp_diff : ∀ k, (diff k).comp (diff (k + 1)) = 0
  /-- Chain spaces vanish strictly above degree `N`. -/
  vanish : ∀ k, N < k → Subsingleton (chain k)
attribute [instance] BoundedChainComplex.instAddCommGroup BoundedChainComplex.instModule
  BoundedChainComplex.instFiniteDimensional
namespace BoundedChainComplex
variable {K : Type v} [Field K] {N : ℕ}
/-- The `k`-cycles submodule (`⊤` at `k = 0`, `ker (diff m)` at `k = m + 1`). -/
@[expose] def cycles (C : BoundedChainComplex K N) : (k : ℕ) → Submodule K (C.chain k)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (C.diff m)

/-- Degree-`0` cycles equal `⊤`. -/
@[simp] theorem cycles_zero (C : BoundedChainComplex K N) : C.cycles 0 = ⊤ := rfl

/-- Degree-`(m + 1)` cycles equal `ker (C.diff m)`. -/
@[simp] theorem cycles_succ (C : BoundedChainComplex K N) (m : ℕ) :
    C.cycles (m + 1) = LinearMap.ker (C.diff m) := rfl

/-- The `k`-boundaries submodule `LinearMap.range (C.diff k)`. -/
@[expose] def boundaries (C : BoundedChainComplex K N) (k : ℕ) : Submodule K (C.chain k) :=
  LinearMap.range (C.diff k)

/-- Boundaries are contained in cycles in every degree. -/
theorem boundaries_le_cycles (C : BoundedChainComplex K N) (k : ℕ) :
    C.boundaries k ≤ C.cycles k := by
  cases k with
  | zero => exact le_top
  | succ m => exact LinearMap.range_le_ker_iff.mpr (C.diff_comp_diff m)

/-- Degree-`k` homology `cycles C k ⧸ (boundaries C k).comap (cycles C k).subtype`. -/
@[expose] def Homology (C : BoundedChainComplex K N) (k : ℕ) : Type u :=
  (C.cycles k) ⧸ (C.boundaries k).comap (C.cycles k).subtype

instance instAddCommGroupHomology (C : BoundedChainComplex K N) (k : ℕ) :
    AddCommGroup (C.Homology k) := Submodule.Quotient.addCommGroup _

instance instModuleHomology (C : BoundedChainComplex K N) (k : ℕ) :
    Module K (C.Homology k) := Submodule.Quotient.module _

instance instFiniteDimensionalHomology (C : BoundedChainComplex K N) (k : ℕ) :
    FiniteDimensional K (C.Homology k) :=
  inferInstanceAs
    (FiniteDimensional K ((C.cycles k) ⧸ (C.boundaries k).comap (C.cycles k).subtype))

/-- Canonical quotient map from `k`-cycles to degree-`k` homology. -/
@[expose] def homologyMk (C : BoundedChainComplex K N) (k : ℕ) :
    C.cycles k →ₗ[K] C.Homology k := ((C.boundaries k).comap (C.cycles k).subtype).mkQ

/-- `homologyMk` is surjective. -/
theorem homologyMk_surjective (C : BoundedChainComplex K N) (k : ℕ) :
    Function.Surjective (C.homologyMk k) := Submodule.mkQ_surjective _

/-- Kernel characterization of `homologyMk`. -/
@[simp] theorem ker_homologyMk (C : BoundedChainComplex K N) (k : ℕ) :
    LinearMap.ker (C.homologyMk k) = (C.boundaries k).comap (C.cycles k).subtype :=
  Submodule.ker_mkQ _

/-- A cycle represents zero in homology iff it lies in `boundaries`. -/
theorem homologyMk_eq_zero_iff (C : BoundedChainComplex K N) (k : ℕ) (z : C.cycles k) :
    C.homologyMk k z = 0 ↔ (z : C.chain k) ∈ C.boundaries k := by
  rw [← LinearMap.mem_ker, ker_homologyMk, Submodule.mem_comap, Submodule.coe_subtype]

/-- Homology vanishes whenever `C.cycles k` is a subsingleton. -/
theorem subsingleton_homology_of_cycles (C : BoundedChainComplex K N) (k : ℕ)
    [Subsingleton (C.cycles k)] : Subsingleton (C.Homology k) :=
  ⟨fun x y => by
    obtain ⟨zx, rfl⟩ := C.homologyMk_surjective k x
    obtain ⟨zy, rfl⟩ := C.homologyMk_surjective k y; rw [Subsingleton.elim zx zy]⟩

/-- Homology vanishes in degrees strictly above `N`. -/
theorem subsingleton_homology_of_gt (C : BoundedChainComplex K N) {k : ℕ} (hk : N < k) :
    Subsingleton (C.Homology k) := by
  have := C.vanish k hk
  have : Subsingleton (C.cycles k) := ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
  exact C.subsingleton_homology_of_cycles k

/-- The `k`-th Betti number `dim_K H_k(C)`. -/
@[expose] noncomputable def bettiNumber (C : BoundedChainComplex K N) (k : ℕ) : ℕ :=
  Module.finrank K (C.Homology k)

/-- Betti numbers vanish strictly above degree `N`. -/
theorem bettiNumber_eq_zero_of_gt (C : BoundedChainComplex K N) {k : ℕ} (hk : N < k) :
    C.bettiNumber k = 0 := by
  have := C.subsingleton_homology_of_gt hk; exact Module.finrank_zero_of_subsingleton

/-- Total Betti number `∑_{k=0}^N dim_K H_k(C)`. -/
@[expose] noncomputable def totalBettiNumber (C : BoundedChainComplex K N) : ℕ :=
  ∑ k ∈ Finset.range (N + 1), C.bettiNumber k

/-- Euler characteristic `∑_{k=0}^N (-1)^k dim_K C_k`. -/
@[expose] noncomputable def eulerChar (C : BoundedChainComplex K N) : ℤ :=
  ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (C.chain k) : ℤ)
end BoundedChainComplex
private theorem betti_add_boundaries_eq_cycles {K : Type v} [Field K] {N : ℕ}
    (C : BoundedChainComplex K N) (k : ℕ) :
    C.bettiNumber k + Module.finrank K (C.boundaries k) = Module.finrank K (C.cycles k) := by
  let S := (C.boundaries k).comap (C.cycles k).subtype
  have hmap : S.map (C.cycles k).subtype = C.boundaries k := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_of_le_right (C.boundaries_le_cycles k)
  rw [BoundedChainComplex.bettiNumber, ← hmap, Submodule.finrank_map_subtype_eq]
  exact Submodule.finrank_quotient_add_finrank S

private theorem boundaries_top_eq_bot {K : Type v} [Field K] {N : ℕ}
    (C : BoundedChainComplex K N) : C.boundaries N = ⊥ := by
  have := C.vanish (N + 1) (Nat.lt_succ_self N); rw [BoundedChainComplex.boundaries, eq_bot_iff]
  rintro x ⟨y, rfl⟩; rw [Subsingleton.elim y 0, map_zero]; exact Submodule.zero_mem _

private theorem alternating_telescope {R : Type*} [CommRing R] (f : ℕ → R) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
      ((-1 : R) ^ k * (match k with | 0 => (0 : R) | m + 1 => f m) + (-1 : R) ^ k * f k) =
      (-1 : R) ^ N * f N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- The Euler–Poincaré formula: `C.eulerChar` equals the alternating sum of its Betti numbers. -/
theorem eulerChar_eq_alternating_betti {K : Type v} [Field K] {N : ℕ}
    (C : BoundedChainComplex K N) :
    C.eulerChar = ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (C.bettiNumber k : ℤ) := by
  let b : ℕ → ℤ := fun k => (Module.finrank K (C.boundaries k) : ℤ)
  let c : ℕ → ℤ := fun k => (Module.finrank K (C.chain k) : ℤ)
  let h : ℕ → ℤ := fun k => (C.bettiNumber k : ℤ)
  have hrel : ∀ k, c k - h k = (match k with | 0 => (0 : ℤ) | m + 1 => b m) + b k := fun k => by
    have hb := betti_add_boundaries_eq_cycles C k
    cases k with
    | zero =>
      have hz : Module.finrank K (C.cycles 0) = Module.finrank K (C.chain 0) := finrank_top K _
      dsimp only [c, h, b]; omega
    | succ m =>
      have hc : Module.finrank K (C.boundaries m) + Module.finrank K (C.cycles (m + 1)) =
          Module.finrank K (C.chain (m + 1)) := LinearMap.finrank_range_add_finrank_ker (C.diff m)
      dsimp only [c, h, b]; omega
  have hdiff : C.eulerChar - ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * h k =
      (-1 : ℤ) ^ N * b N := by
    rw [BoundedChainComplex.eulerChar, ← Finset.sum_sub_distrib]
    calc ∑ k ∈ Finset.range (N + 1), ((-1 : ℤ) ^ k * c k - (-1 : ℤ) ^ k * h k)
        = ∑ k ∈ Finset.range (N + 1),
            ((-1 : ℤ) ^ k * (match k with | 0 => (0 : ℤ) | m + 1 => b m) + (-1 : ℤ) ^ k * b k) :=
          Finset.sum_congr rfl fun k _ => by linear_combination (-1 : ℤ) ^ k * hrel k
      _ = (-1 : ℤ) ^ N * b N := alternating_telescope b N
  have hbN : b N = 0 := by dsimp only [b]; rw [boundaries_top_eq_bot C, finrank_bot]; rfl
  rw [hbN, mul_zero] at hdiff; exact sub_eq_zero.mp hdiff

/-! ## Short Exact Sequences and Connecting Homomorphisms -/
private theorem comp_eq {R : Type*} [Semiring R] {M₁ M₂ M₃ M₄ : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid M₄] [Module R M₄]
    {f : M₂ →ₗ[R] M₄} {g : M₁ →ₗ[R] M₂} {h : M₃ →ₗ[R] M₄} {k : M₁ →ₗ[R] M₃}
    (heq : f.comp g = h.comp k) (x : M₁) : f (g x) = h (k x) := LinearMap.congr_fun heq x

private theorem comp_zero {R : Type*} [Semiring R] {M₁ M₂ M₃ : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₃] [Module R M₃] {f : M₂ →ₗ[R] M₃} {g : M₁ →ₗ[R] M₂}
    (heq : f.comp g = 0) (x : M₁) : f (g x) = 0 := LinearMap.congr_fun heq x
section ShortExact
variable {K : Type v} [Field K] {N : ℕ} {A B C : BoundedChainComplex K N}
private structure ChainShortExact (A B C : BoundedChainComplex K N) where
  i : ∀ k, A.chain k →ₗ[K] B.chain k
  p : ∀ k, B.chain k →ₗ[K] C.chain k
  i_comm : ∀ k, (B.diff k).comp (i (k + 1)) = (i k).comp (A.diff k)
  p_comm : ∀ k, (C.diff k).comp (p (k + 1)) = (p k).comp (B.diff k)
  i_inj : ∀ k, Function.Injective (i k)
  p_surj : ∀ k, Function.Surjective (p k)
  exact_deg : ∀ k (x : B.chain k), (∃ a, i k a = x) ↔ p k x = 0

private theorem chainMap_mem_cycles (f : ∀ k, A.chain k →ₗ[K] B.chain k)
    (hf : ∀ k, (B.diff k).comp (f (k + 1)) = (f k).comp (A.diff k))
    (k : ℕ) {x : A.chain k} (hx : x ∈ A.cycles k) : f k x ∈ B.cycles k := by
  cases k with
  | zero => trivial
  | succ m =>
    change B.diff m (f (m + 1) x) = 0
    rw [comp_eq (hf m) x, show A.diff m x = 0 from hx, map_zero]

private def inducedHomologyOfMap (f : ∀ k, A.chain k →ₗ[K] B.chain k)
    (hf : ∀ k, (B.diff k).comp (f (k + 1)) = (f k).comp (A.diff k))
    (k : ℕ) : A.Homology k →ₗ[K] B.Homology k :=
  Submodule.liftQ ((A.boundaries k).comap (A.cycles k).subtype)
    ((B.homologyMk k).comp (((f k).comp (A.cycles k).subtype).codRestrict (B.cycles k)
      fun x => chainMap_mem_cycles f hf k x.2))
    (fun x ⟨u, hu⟩ => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, B.homologyMk_eq_zero_iff]
      exact ⟨f (k + 1) u, by
        change B.diff k (f (k + 1) u) = f k x.1; rw [comp_eq (hf k) u, hu]; rfl⟩)

private theorem inducedHomologyOfMap_mk (f : ∀ k, A.chain k →ₗ[K] B.chain k)
    (hf : ∀ k, (B.diff k).comp (f (k + 1)) = (f k).comp (A.diff k))
    (k : ℕ) (x : A.cycles k) (hx : f k x.1 ∈ B.cycles k) :
    inducedHomologyOfMap f hf k (A.homologyMk k x) = B.homologyMk k ⟨f k x.1, hx⟩ := rfl

private theorem connectWitness_exists (S : ChainShortExact A B C)
    (k : ℕ) (z : C.cycles (k + 1)) :
    ∃ (b : B.chain (k + 1)) (a : A.cycles k), S.p (k + 1) b = z.1 ∧ S.i k a.1 = B.diff k b := by
  obtain ⟨b, hb⟩ := S.p_surj (k + 1) z.1
  have hker : S.p k (B.diff k b) = 0 := by rw [← comp_eq (S.p_comm k) b, hb]; exact z.2
  obtain ⟨a0, ha0⟩ := (S.exact_deg k (B.diff k b)).mpr hker
  have ha_cyc : a0 ∈ A.cycles k := by
    cases k with
    | zero => trivial
    | succ m =>
      change A.diff m a0 = 0; apply S.i_inj m
      rw [← comp_eq (S.i_comm m) a0, ha0, comp_zero (B.diff_comp_diff m) b, map_zero]
  exact ⟨b, ⟨a0, ha_cyc⟩, hb, ha0⟩

private noncomputable def connectRaw (S : ChainShortExact A B C) (k : ℕ)
    (z : C.cycles (k + 1)) : A.Homology k :=
  A.homologyMk k (Classical.choose (Classical.choose_spec (connectWitness_exists S k z)))

private theorem connectRaw_eq_of_witness (S : ChainShortExact A B C) (k : ℕ)
    {z : C.cycles (k + 1)} {b : B.chain (k + 1)} {a : A.cycles k}
    (hb : S.p (k + 1) b = z.1) (ha : S.i k a.1 = B.diff k b) :
    connectRaw S k z = A.homologyMk k a := by
  let b0 := Classical.choose (connectWitness_exists S k z)
  let h0 := Classical.choose_spec (connectWitness_exists S k z)
  let a0 := Classical.choose h0; have ha0 := Classical.choose_spec h0
  change A.homologyMk k a0 = A.homologyMk k a
  rw [← sub_eq_zero, ← map_sub, A.homologyMk_eq_zero_iff]
  obtain ⟨u, hu⟩ := (S.exact_deg (k + 1) (b0 - b)).mpr (by rw [map_sub, ha0.1, hb, sub_self])
  exact ⟨u, S.i_inj k <| by
    rw [← comp_eq (S.i_comm k) u, hu, map_sub, ← ha0.2, ← ha, ← map_sub]; rfl⟩

private noncomputable def connectingHom (S : ChainShortExact A B C) (k : ℕ) :
    C.Homology (k + 1) →ₗ[K] A.Homology k :=
  Submodule.liftQ ((C.boundaries (k + 1)).comap (C.cycles (k + 1)).subtype)
    { toFun := connectRaw S k
      map_add' := fun z1 z2 => by
        obtain ⟨b1, a1, hb1, ha1⟩ := connectWitness_exists S k z1
        obtain ⟨b2, a2, hb2, ha2⟩ := connectWitness_exists S k z2
        rw [connectRaw_eq_of_witness S k hb1 ha1, connectRaw_eq_of_witness S k hb2 ha2, ← map_add]
        exact connectRaw_eq_of_witness S k (b := b1 + b2) (a := a1 + a2)
          (by rw [map_add, hb1, hb2]; rfl) (by rw [Submodule.coe_add, map_add, map_add, ha1, ha2])
      map_smul' := fun c z => by
        obtain ⟨b, a, hb, ha⟩ := connectWitness_exists S k z
        rw [connectRaw_eq_of_witness S k hb ha, RingHom.id_apply, ← map_smul]
        exact connectRaw_eq_of_witness S k (b := c • b) (a := c • a)
          (by rw [map_smul, hb]; rfl) (by rw [SetLike.val_smul, map_smul, map_smul, ha]) }
    (fun z ⟨w, hw⟩ => by
      rw [LinearMap.mem_ker]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      obtain ⟨b', hb'⟩ := S.p_surj (k + 2) w
      obtain ⟨b, a, hb, ha⟩ := connectWitness_exists S k z
      rw [connectRaw_eq_of_witness S k hb ha, A.homologyMk_eq_zero_iff]
      obtain ⟨u, hu⟩ := (S.exact_deg (k + 1) (b - B.diff (k + 1) b')).mpr (by
        rw [map_sub, hb, ← comp_eq (S.p_comm (k + 1)) b', hb', hw, Submodule.coe_subtype, sub_self])
      exact ⟨u, S.i_inj k <| by
        rw [← comp_eq (S.i_comm k) u, hu, map_sub, comp_zero (B.diff_comp_diff k) b',
          sub_zero, ha]⟩)

private theorem range_induced_i_eq_ker_induced_p (S : ChainShortExact A B C) (k : ℕ) :
    LinearMap.range (inducedHomologyOfMap S.i S.i_comm k) =
      LinearMap.ker (inducedHomologyOfMap S.p S.p_comm k) := by
  ext y; constructor
  · rintro ⟨x, rfl⟩; obtain ⟨a, rfl⟩ := A.homologyMk_surjective k x
    have hi := chainMap_mem_cycles S.i S.i_comm k a.2
    rw [LinearMap.mem_ker, inducedHomologyOfMap_mk S.i S.i_comm k a hi,
      inducedHomologyOfMap_mk S.p S.p_comm k ⟨S.i k a.1, hi⟩
        (chainMap_mem_cycles S.p S.p_comm k hi), C.homologyMk_eq_zero_iff]
    change S.p k (S.i k a.1) ∈ C.boundaries k
    rw [(S.exact_deg k _).mp ⟨a.1, rfl⟩]; exact Submodule.zero_mem _
  · intro hy; obtain ⟨b, rfl⟩ := B.homologyMk_surjective k y
    rw [LinearMap.mem_ker, inducedHomologyOfMap_mk S.p S.p_comm k b
      (chainMap_mem_cycles S.p S.p_comm k b.2), C.homologyMk_eq_zero_iff] at hy
    obtain ⟨w, hw⟩ := hy; obtain ⟨b', hb'⟩ := S.p_surj (k + 1) w
    obtain ⟨a0, ha0⟩ := (S.exact_deg k (b.1 - B.diff k b')).mpr (by
      rw [map_sub, ← comp_eq (S.p_comm k) b', hb', hw, sub_self])
    have ha_cyc : a0 ∈ A.cycles k := by
      cases k with
      | zero => trivial
      | succ m =>
        change A.diff m a0 = 0; apply S.i_inj m
        rw [← comp_eq (S.i_comm m) a0, ha0, map_sub, show B.diff m b.1 = 0 from b.2,
          comp_zero (B.diff_comp_diff m) b', sub_zero, map_zero]
    refine ⟨A.homologyMk k ⟨a0, ha_cyc⟩, ?_⟩
    rw [inducedHomologyOfMap_mk S.i S.i_comm k ⟨a0, ha_cyc⟩
      (chainMap_mem_cycles S.i S.i_comm k ha_cyc), ← sub_eq_zero, ← map_sub,
      B.homologyMk_eq_zero_iff]
    exact ⟨-b', by simp [ha0]⟩

private theorem range_connecting_eq_ker_induced_i (S : ChainShortExact A B C) (k : ℕ) :
    LinearMap.range (connectingHom S k) =
      LinearMap.ker (inducedHomologyOfMap S.i S.i_comm k) := by
  ext x; constructor
  · rintro ⟨z, rfl⟩; obtain ⟨z0, rfl⟩ := C.homologyMk_surjective (k + 1) z
    obtain ⟨b, a, hb, ha⟩ := connectWitness_exists S k z0
    rw [show connectingHom S k (C.homologyMk (k + 1) z0) = A.homologyMk k a from
      connectRaw_eq_of_witness S k hb ha, LinearMap.mem_ker,
      inducedHomologyOfMap_mk S.i S.i_comm k a (chainMap_mem_cycles S.i S.i_comm k a.2),
      B.homologyMk_eq_zero_iff]
    exact ⟨b, ha.symm⟩
  · intro hx; obtain ⟨a, rfl⟩ := A.homologyMk_surjective k x
    rw [LinearMap.mem_ker, inducedHomologyOfMap_mk S.i S.i_comm k a
      (chainMap_mem_cycles S.i S.i_comm k a.2), B.homologyMk_eq_zero_iff] at hx
    obtain ⟨b, hb⟩ := hx
    have hz : S.p (k + 1) b ∈ C.cycles (k + 1) := by
      change C.diff k (S.p (k + 1) b) = 0
      rw [comp_eq (S.p_comm k) b, hb]; exact (S.exact_deg k _).mp ⟨a.1, rfl⟩
    exact ⟨C.homologyMk (k + 1) ⟨S.p (k + 1) b, hz⟩, connectRaw_eq_of_witness S k rfl hb.symm⟩

private theorem range_induced_p_succ_eq_ker_connecting (S : ChainShortExact A B C) (m : ℕ) :
    LinearMap.range (inducedHomologyOfMap S.p S.p_comm (m + 1)) =
      LinearMap.ker (connectingHom S m) := by
  ext z; constructor
  · rintro ⟨y, rfl⟩; obtain ⟨b, rfl⟩ := B.homologyMk_surjective (m + 1) y
    have hp := chainMap_mem_cycles S.p S.p_comm (m + 1) b.2
    rw [LinearMap.mem_ker, inducedHomologyOfMap_mk S.p S.p_comm (m + 1) b hp]
    rw [show connectingHom S m (C.homologyMk (m + 1) ⟨S.p (m + 1) b.1, hp⟩) = A.homologyMk m 0 from
      connectRaw_eq_of_witness S m rfl (by
        rw [ZeroMemClass.coe_zero, map_zero, show B.diff m b.1 = 0 from b.2]), map_zero]
  · intro hz; obtain ⟨z0, rfl⟩ := C.homologyMk_surjective (m + 1) z
    obtain ⟨b, a, hb, ha⟩ := connectWitness_exists S m z0
    rw [LinearMap.mem_ker, show connectingHom S m (C.homologyMk (m + 1) z0) = A.homologyMk m a from
      connectRaw_eq_of_witness S m hb ha, A.homologyMk_eq_zero_iff] at hz
    obtain ⟨a', ha'⟩ := hz
    have hcyc : b - S.i (m + 1) a' ∈ B.cycles (m + 1) := by
      change B.diff m (b - S.i (m + 1) a') = 0
      rw [map_sub, comp_eq (S.i_comm m) a', ha', ha, sub_self]
    refine ⟨B.homologyMk (m + 1) ⟨b - S.i (m + 1) a', hcyc⟩, ?_⟩
    rw [inducedHomologyOfMap_mk S.p S.p_comm (m + 1) ⟨b - S.i (m + 1) a', hcyc⟩
      (chainMap_mem_cycles S.p S.p_comm (m + 1) hcyc)]
    congr 1; apply Subtype.ext; change S.p (m + 1) (b - S.i (m + 1) a') = z0.1
    rw [map_sub, (S.exact_deg (m + 1) _).mp ⟨a', rfl⟩, sub_zero, hb]

private theorem shortExact_betti_relation (S : ChainShortExact A B C) :
    ∃ r : ℕ → ℕ, r 0 = 0 ∧ r (N + 1) = 0 ∧ (∀ k, r k ≤ C.bettiNumber k) ∧
      ∀ k ≤ N, B.bettiNumber k + r k + r (k + 1) = A.bettiNumber k + C.bettiNumber k := by
  let r : ℕ → ℕ := fun | 0 => 0 | m + 1 => Module.finrank K (LinearMap.range (connectingHom S m))
  refine ⟨r, rfl, ?_, ?_, ?_⟩
  · have hC : C.bettiNumber (N + 1) = 0 := C.bettiNumber_eq_zero_of_gt (Nat.lt_succ_self N)
    have hr := LinearMap.finrank_range_add_finrank_ker (connectingHom S N)
    dsimp only [r]; rw [BoundedChainComplex.bettiNumber] at hC; omega
  · intro k; cases k with
    | zero => exact Nat.zero_le _
    | succ m =>
      have hr := LinearMap.finrank_range_add_finrank_ker (connectingHom S m)
      dsimp only [r]; rw [BoundedChainComplex.bettiNumber]; omega
  · intro k _
    have hi := LinearMap.finrank_range_add_finrank_ker (inducedHomologyOfMap S.i S.i_comm k)
    have hp := LinearMap.finrank_range_add_finrank_ker (inducedHomologyOfMap S.p S.p_comm k)
    rw [← range_connecting_eq_ker_induced_i S k] at hi
    rw [← range_induced_i_eq_ker_induced_p S k] at hp
    cases k with
    | zero =>
      have hsurj : Function.Surjective (inducedHomologyOfMap S.p S.p_comm 0) := fun z => by
        obtain ⟨z0, rfl⟩ := C.homologyMk_surjective 0 z; obtain ⟨b, hb⟩ := S.p_surj 0 z0.1
        refine ⟨B.homologyMk 0 ⟨b, trivial⟩, ?_⟩
        rw [inducedHomologyOfMap_mk S.p S.p_comm 0 ⟨b, trivial⟩ trivial]
        exact congrArg (C.homologyMk 0) (Subtype.ext hb)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hp
      dsimp only [r]; rw [BoundedChainComplex.bettiNumber, BoundedChainComplex.bettiNumber,
        BoundedChainComplex.bettiNumber]; omega
    | succ m =>
      have hc := LinearMap.finrank_range_add_finrank_ker (connectingHom S m)
      rw [← range_induced_p_succ_eq_ker_connecting S m] at hc
      dsimp only [r]; rw [BoundedChainComplex.bettiNumber, BoundedChainComplex.bettiNumber,
        BoundedChainComplex.bettiNumber]; omega
end ShortExact

/-! ## Cellular `ℤ/2ℤ`-Involutions and P. A. Smith Mod-2 Borel Inequality -/
/-- A finite cellular chain complex over `𝔽₂` with a cellular involution `sigma` whose fixed locus
forms a subcomplex. -/
structure CellularInvolutionComplex (N : ℕ) where
  /-- Type of `k`-cells. -/
  cells : ℕ → Type u
  /-- Finiteness of `cells k`. -/
  [fintype : ∀ k, Fintype (cells k)]
  /-- Decidable equality on `cells k`. -/
  [decidableEq : ∀ k, DecidableEq (cells k)]
  /-- Cells vanish strictly above degree `N`. -/
  vanish : ∀ k, N < k → IsEmpty (cells k)
  /-- Cellular involution on `k`-cells. -/
  sigma : ∀ k, cells k → cells k
  /-- `sigma k` is an involution. -/
  sigma_involutive : ∀ k c, sigma k (sigma k c) = c
  /-- Boundary differential over `ZMod 2`. -/
  diff : ∀ k, (cells (k + 1) → ZMod 2) →ₗ[ZMod 2] (cells k → ZMod 2)
  /-- Consecutive differentials compose to zero. -/
  diff_comp_diff : ∀ k, (diff k).comp (diff (k + 1)) = 0
  /-- Equivariance of `diff` with `sigma`. -/
  diff_comm_tau :
    ∀ k (v : cells (k + 1) → ZMod 2) (c : cells k),
      diff k (fun d => v (sigma (k + 1) d)) c = diff k v (sigma k c)
  /-- Fixed cells form a subcomplex. -/
  fixed_subcomplex :
    ∀ k (v : cells (k + 1) → ZMod 2),
      (∀ d, sigma (k + 1) d ≠ d → v d = 0) → ∀ c, sigma k c ≠ c → diff k v c = 0
attribute [instance] CellularInvolutionComplex.fintype CellularInvolutionComplex.decidableEq
namespace CellularInvolutionComplex
variable {N : ℕ}
/-- Linear involution `τ_k` on `𝔽₂`-chains induced by `sigma k`. -/
@[expose] def tau (X : CellularInvolutionComplex N) (k : ℕ) :
    (X.cells k → ZMod 2) →ₗ[ZMod 2] (X.cells k → ZMod 2) where
  toFun v c := v (X.sigma k c); map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluation of `tau`. -/
@[simp] theorem tau_apply (X : CellularInvolutionComplex N) (k : ℕ)
    (v : X.cells k → ZMod 2) (c : X.cells k) : X.tau k v c = v (X.sigma k c) := rfl

/-- Equivariance of `X.diff k` with `X.tau`. -/
theorem diff_comp_tau (X : CellularInvolutionComplex N) (k : ℕ) :
    (X.diff k).comp (X.tau (k + 1)) = (X.tau k).comp (X.diff k) :=
  LinearMap.ext fun v => funext fun c => X.diff_comm_tau k v c

/-- Submodule of degree-`k` chains supported on `sigma k`-fixed cells. -/
@[expose] def fixedSubmodule (X : CellularInvolutionComplex N) (k : ℕ) :
    Submodule (ZMod 2) (X.cells k → ZMod 2) where
  carrier := {v | ∀ c, X.sigma k c ≠ c → v c = 0}
  add_mem' ha hb c hc := by simp [ha c hc, hb c hc]
  zero_mem' _ _ := rfl; smul_mem' _ _ hx c hc := by simp [hx c hc]

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

/-- Over `𝔽₂`, `(1 + τ_k)² = 0`, so `range (1 + τ_k) ≤ ker (1 + τ_k)`. -/
theorem range_one_add_tau_le_ker (X : CellularInvolutionComplex N) (k : ℕ) :
    LinearMap.range (1 + X.tau k) ≤ LinearMap.ker (1 + X.tau k) := by
  rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]; ext c
  change (v c + v (X.sigma k c)) + (v (X.sigma k c) + v (X.sigma k (X.sigma k c))) = 0
  rw [X.sigma_involutive k c]
  have h1 := zmod2_add_self (v c); have h2 := zmod2_add_self (v (X.sigma k c))
  linear_combination h1 + h2

/-- Fixed-supported chains are disjoint from `range (1 + τ_k)` over `𝔽₂`. -/
theorem disjoint_fixedSubmodule_range_one_add_tau (X : CellularInvolutionComplex N) (k : ℕ) :
    Disjoint (X.fixedSubmodule k) (LinearMap.range (1 + X.tau k)) := by
  rw [Submodule.disjoint_def]; intro v hvF ⟨u, hu⟩; subst hu; ext c
  by_cases hfix : X.sigma k c = c
  · change u c + u (X.sigma k c) = 0; rw [hfix]; exact zmod2_add_self (u c)
  · exact hvF c hfix

/-- Exact `𝔽₂` decomposition `ker (1 + τ_k) = fixedSubmodule ⊔ range (1 + τ_k)`. -/
theorem ker_one_add_tau_eq_sup (X : CellularInvolutionComplex N) (k : ℕ) :
    LinearMap.ker (1 + X.tau k) = X.fixedSubmodule k ⊔ LinearMap.range (1 + X.tau k) := by
  apply le_antisymm
  · intro v hv
    have hvinv : ∀ c, v (X.sigma k c) = v c := fun c => by
      have h0 : v c + v (X.sigma k c) = 0 := congr_fun (LinearMap.mem_ker.mp hv) c
      linear_combination h0 - zmod2_add_self (v c)
    let e := Fintype.equivFin (X.cells k)
    let vF : X.cells k → ZMod 2 := fun c => if X.sigma k c = c then v c else 0
    let u : X.cells k → ZMod 2 := fun c => if e c < e (X.sigma k c) then v c else 0
    have hv_eq : v = vF + (1 + X.tau k) u := by
      ext c; change v c = vF c + (u c + u (X.sigma k c)); dsimp only [vF, u]
      by_cases hfix : X.sigma k c = c
      · simp [hfix]
      · rcases lt_or_gt_of_ne (fun h => hfix (e.injective h).symm) with hlt | hgt
        · simp [hfix, hlt, X.sigma_involutive k c, not_lt_of_gt hlt]
        · simp [hfix, not_lt_of_gt hgt, X.sigma_involutive k c, hgt, hvinv c]
    rw [hv_eq]; exact Submodule.add_mem_sup (fun c hc => by simp [vF, hc]) ⟨u, rfl⟩
  · refine sup_le ?_ (X.range_one_add_tau_le_ker k)
    intro v hv; rw [LinearMap.mem_ker]; ext c; change v c + v (X.sigma k c) = 0
    by_cases hfix : X.sigma k c = c
    · rw [hfix]; exact zmod2_add_self (v c)
    · rw [hv c hfix, hv (X.sigma k c) (by rw [X.sigma_involutive k c]; exact Ne.symm hfix),
        add_zero]

/-- Extension-by-zero linear map from fixed-cell chains to all chains. -/
@[expose] def extendFixed (X : CellularInvolutionComplex N) (k : ℕ) :
    ({c : X.cells k // X.sigma k c = c} → ZMod 2) →ₗ[ZMod 2] (X.cells k → ZMod 2) where
  toFun w c := if h : X.sigma k c = c then w ⟨c, h⟩ else 0
  map_add' _ _ := by ext c; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext c; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Restriction linear map from all chains to fixed-cell chains. -/
@[expose] def restrictFixed (X : CellularInvolutionComplex N) (k : ℕ) :
    (X.cells k → ZMod 2) →ₗ[ZMod 2] ({c : X.cells k // X.sigma k c = c} → ZMod 2) where
  toFun v c := v c.1; map_add' _ _ := rfl; map_smul' _ _ := rfl

private theorem extendFixed_injective (X : CellularInvolutionComplex N) (k : ℕ) :
    Function.Injective (X.extendFixed k) := fun _ _ hw => by
  ext ⟨c, hc⟩; simpa [extendFixed, hc] using congr_fun hw c

private theorem extendFixed_mem_fixedSubmodule (X : CellularInvolutionComplex N) (k : ℕ)
    (w : {c : X.cells k // X.sigma k c = c} → ZMod 2) :
    X.extendFixed k w ∈ X.fixedSubmodule k := fun c hc => by simp [extendFixed, hc]

private theorem extendFixed_restrictFixed_of_mem (X : CellularInvolutionComplex N) (k : ℕ)
    {v : X.cells k → ZMod 2} (hv : v ∈ X.fixedSubmodule k) :
    X.extendFixed k (X.restrictFixed k v) = v := by
  ext c; by_cases h : X.sigma k c = c
  · simp [extendFixed, restrictFixed, h]
  · simp [extendFixed, h, hv c h]

/-- Total chain complex `C_*(X; 𝔽₂)`. -/
@[expose] def totalComplex (X : CellularInvolutionComplex N) : BoundedChainComplex (ZMod 2) N where
  chain k := X.cells k → ZMod 2; diff := X.diff; diff_comp_diff := X.diff_comp_diff
  vanish k hk := ⟨fun _ _ => funext fun c => ((X.vanish k hk).false c).elim⟩

/-- Fixed-point subcomplex `C_*(X^τ; 𝔽₂)` on `{c // sigma k c = c} → ZMod 2`. -/
@[expose] def fixedComplex (X : CellularInvolutionComplex N) : BoundedChainComplex (ZMod 2) N where
  chain k := {c : X.cells k // X.sigma k c = c} → ZMod 2
  diff k := (X.restrictFixed k).comp ((X.diff k).comp (X.extendFixed (k + 1)))
  diff_comp_diff k := LinearMap.ext fun w => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [X.extendFixed_restrictFixed_of_mem (k + 1)
      (X.fixed_subcomplex (k + 1) _ (X.extendFixed_mem_fixedSubmodule (k + 2) w)),
      comp_zero (X.diff_comp_diff k), map_zero]
  vanish k hk := ⟨fun _ _ => funext fun c => ((X.vanish k hk).false c.1).elim⟩

/-- `X.diff k` preserves `range (1 + τ)`. -/
theorem diff_maps_range_one_add_tau (X : CellularInvolutionComplex N) (k : ℕ)
    {v : X.cells (k + 1) → ZMod 2} (hv : v ∈ LinearMap.range (1 + X.tau (k + 1))) :
    X.diff k v ∈ LinearMap.range (1 + X.tau k) := by
  obtain ⟨u, rfl⟩ := hv; refine ⟨X.diff k u, ?_⟩
  change X.diff k u + X.tau k (X.diff k u) = X.diff k (u + X.tau (k + 1) u)
  rw [map_add, comp_eq (X.diff_comp_tau k) u]

/-- Image subcomplex `C_*(ρ(X))` given in degree `k` by `LinearMap.range (1 + τ_k)`. -/
@[expose] def rhoComplex (X : CellularInvolutionComplex N) : BoundedChainComplex (ZMod 2) N where
  chain k := LinearMap.range (1 + X.tau k)
  diff k := (X.diff k).restrict fun _ hv => X.diff_maps_range_one_add_tau k hv
  diff_comp_diff k := LinearMap.ext fun ⟨v, _⟩ => Subtype.ext <|
    LinearMap.congr_fun (X.diff_comp_diff k) v
  vanish k hk := ⟨fun _ _ => Subtype.ext <| funext fun c => ((X.vanish k hk).false c).elim⟩
end CellularInvolutionComplex
private def directSumChainComplex {K : Type v} [Field K] {N : ℕ}
    (A B : BoundedChainComplex K N) : BoundedChainComplex K N where
  chain k := A.chain k × B.chain k; diff k := LinearMap.prodMap (A.diff k) (B.diff k)
  diff_comp_diff k := LinearMap.ext fun ⟨a, b⟩ => Prod.ext
    (LinearMap.congr_fun (A.diff_comp_diff k) a) (LinearMap.congr_fun (B.diff_comp_diff k) b)
  vanish k hk := by
    have := A.vanish k hk; have := B.vanish k hk
    exact ⟨fun x y => Prod.ext (Subsingleton.elim x.1 y.1) (Subsingleton.elim x.2 y.2)⟩

private theorem directSum_bettiNumber {K : Type v} [Field K] {N : ℕ}
    (A B : BoundedChainComplex K N) (k : ℕ) :
    (directSumChainComplex A B).bettiNumber k = A.bettiNumber k + B.bettiNumber k := by
  let fA : (directSumChainComplex A B).cycles k →ₗ[K] A.cycles k :=
    { toFun := fun x => ⟨x.1.1, by
        cases k with
        | zero => trivial
        | succ m => exact congrArg Prod.fst (show (A.diff m x.1.1, B.diff m x.1.2) = 0 from x.2)⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fB : (directSumChainComplex A B).cycles k →ₗ[K] B.cycles k :=
    { toFun := fun x => ⟨x.1.2, by
        cases k with
        | zero => trivial
        | succ m => exact congrArg Prod.snd (show (A.diff m x.1.1, B.diff m x.1.2) = 0 from x.2)⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let q : (directSumChainComplex A B).cycles k →ₗ[K] A.Homology k × B.Homology k :=
    LinearMap.prod ((A.homologyMk k).comp fA) ((B.homologyMk k).comp fB)
  have hq_surj : Function.Surjective q := fun ⟨x, y⟩ => by
    obtain ⟨ax, rfl⟩ := A.homologyMk_surjective k x; obtain ⟨by_, rfl⟩ :=
      B.homologyMk_surjective k y
    refine ⟨⟨(ax.1, by_.1), by
      cases k with
      | zero => trivial
      | succ m => change (A.diff m ax.1, B.diff m by_.1) = 0; exact Prod.ext ax.2 by_.2⟩, rfl⟩
  have hq_ker : LinearMap.ker q = ((directSumChainComplex A B).boundaries k).comap
      ((directSumChainComplex A B).cycles k).subtype := by
    ext ⟨⟨a, b⟩, hab⟩
    change (A.homologyMk k (fA ⟨(a, b), hab⟩), B.homologyMk k (fB ⟨(a, b), hab⟩)) = (0, 0) ↔
      (a, b) ∈ (directSumChainComplex A B).boundaries k
    rw [Prod.ext_iff, A.homologyMk_eq_zero_iff, B.homologyMk_eq_zero_iff]
    exact ⟨fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => ⟨(u, v), Prod.ext hu hv⟩,
      fun ⟨⟨u, v⟩, huv⟩ => ⟨⟨u, congrArg Prod.fst huv⟩, ⟨v, congrArg Prod.snd huv⟩⟩⟩
  let e : (directSumChainComplex A B).Homology k ≃ₗ[K] A.Homology k × B.Homology k :=
    (Submodule.quotEquivOfEq _ _ hq_ker.symm).trans (q.quotKerEquivOfSurjective hq_surj)
  rw [BoundedChainComplex.bettiNumber, BoundedChainComplex.bettiNumber,
    BoundedChainComplex.bettiNumber, e.finrank_eq]; exact Module.finrank_prod

private def smithInclMap {N : ℕ} (X : CellularInvolutionComplex N) (k : ℕ) :
    (({c : X.cells k // X.sigma k c = c} → ZMod 2) × LinearMap.range (1 + X.tau k)) →ₗ[ZMod 2]
      (X.cells k → ZMod 2) where
  toFun p := X.extendFixed k p.1 + p.2.1
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, map_smul, smul_add]

private def smithProjMap {N : ℕ} (X : CellularInvolutionComplex N) (k : ℕ) :
    (X.cells k → ZMod 2) →ₗ[ZMod 2] LinearMap.range (1 + X.tau k) :=
  LinearMap.rangeRestrict (1 + X.tau k)

private def smithShortExact {N : ℕ} (X : CellularInvolutionComplex N) :
    ChainShortExact (directSumChainComplex X.fixedComplex X.rhoComplex)
      X.totalComplex X.rhoComplex where
  i k := smithInclMap X k; p k := smithProjMap X k
  i_comm k := LinearMap.ext fun ⟨w, ⟨u, _⟩⟩ => by
    change X.diff k (X.extendFixed (k + 1) w + u) =
      X.extendFixed k (X.restrictFixed k (X.diff k (X.extendFixed (k + 1) w))) + X.diff k u
    rw [map_add, X.extendFixed_restrictFixed_of_mem k
      (X.fixed_subcomplex k _ (X.extendFixed_mem_fixedSubmodule (k + 1) w))]
  p_comm k := LinearMap.ext fun (v : X.cells (k + 1) → ZMod 2) => Subtype.ext <| by
    change X.diff k (v + X.tau (k + 1) v) = X.diff k v + X.tau k (X.diff k v)
    rw [map_add, comp_eq (X.diff_comp_tau k) v]
  i_inj k := by
    rintro ⟨(w1 : {c // X.sigma k c = c} → ZMod 2), ⟨u1, hu1⟩⟩
      ⟨(w2 : {c // X.sigma k c = c} → ZMod 2), ⟨u2, hu2⟩⟩ h
    change X.extendFixed k w1 + u1 = X.extendFixed k w2 + u2 at h
    have hdiff : X.extendFixed k (w1 - w2) = u2 - u1 := by
      rw [map_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm u2]; exact h)
    have hzero : X.extendFixed k (w1 - w2) = 0 :=
      (Submodule.disjoint_def.mp (X.disjoint_fixedSubmodule_range_one_add_tau k)) _
        (X.extendFixed_mem_fixedSubmodule k _) (hdiff ▸ Submodule.sub_mem _ hu2 hu1)
    have hw : w1 = w2 := sub_eq_zero.mp (X.extendFixed_injective k (hzero.trans (map_zero _).symm))
    subst hw; have hu : u1 = u2 := by simpa using h
    subst hu; rfl
  p_surj k := fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩
  exact_deg k (v : X.cells k → ZMod 2) := ⟨
    fun ⟨⟨w, ⟨u, hu⟩⟩, h⟩ => by
      subst h
      exact Subtype.ext (LinearMap.mem_ker.mp (by
        rw [X.ker_one_add_tau_eq_sup k]
        exact Submodule.add_mem_sup (X.extendFixed_mem_fixedSubmodule k w) hu)),
    fun hv => by
      have hv' : v ∈ LinearMap.ker (1 + X.tau k) := congrArg Subtype.val hv
      rw [X.ker_one_add_tau_eq_sup k, Submodule.mem_sup] at hv'
      obtain ⟨vF, hvF, u, hu, huv⟩ := hv'
      exact ⟨⟨X.restrictFixed k vF, ⟨u, hu⟩⟩, by
        change X.extendFixed k (X.restrictFixed k vF) + u = v
        rw [X.extendFixed_restrictFixed_of_mem k hvF, huv]⟩⟩

/-- Exact degree-by-degree Betti number relation from the Smith short exact sequence
`0 → fixedComplex ⊕ rhoComplex → totalComplex → rhoComplex → 0`. -/
theorem smithHomologyExactRelation {N : ℕ} (X : CellularInvolutionComplex N) :
    ∃ r : ℕ → ℕ, r 0 = 0 ∧ r (N + 1) = 0 ∧ (∀ k, r k ≤ X.rhoComplex.bettiNumber k) ∧
      ∀ k ≤ N, X.totalComplex.bettiNumber k + r k + r (k + 1) =
        X.fixedComplex.bettiNumber k + 2 * X.rhoComplex.bettiNumber k := by
  obtain ⟨r, hr0, hrN, hrle, hreq⟩ := shortExact_betti_relation (smithShortExact X)
  refine ⟨r, hr0, hrN, hrle, fun k hk => ?_⟩
  have h := hreq k hk; rw [directSum_bettiNumber] at h; omega

/-- P. A. Smith mod-2 Borel inequality, parity congruence, and Euler characteristic congruence. -/
theorem involutiveChainComplex_smithModTwo_inequality {N : ℕ} (X : CellularInvolutionComplex N) :
    X.fixedComplex.totalBettiNumber ≤ X.totalComplex.totalBettiNumber ∧
    X.fixedComplex.totalBettiNumber ≡ X.totalComplex.totalBettiNumber [MOD 2] ∧
    X.fixedComplex.eulerChar ≡ X.totalComplex.eulerChar [ZMOD 2] := by
  obtain ⟨r, hr0, hrN, hrle, hreq⟩ := smithHomologyExactRelation X
  have hsum : X.totalComplex.totalBettiNumber + 2 * (∑ k ∈ Finset.range (N + 1), r k) =
      X.fixedComplex.totalBettiNumber + 2 * X.rhoComplex.totalBettiNumber := by
    have hadd : ∑ k ∈ Finset.range (N + 1), (X.totalComplex.bettiNumber k + r k + r (k + 1)) =
        ∑ k ∈ Finset.range (N + 1),
          (X.fixedComplex.bettiNumber k + 2 * X.rhoComplex.bettiNumber k) :=
      Finset.sum_congr rfl fun k hk => hreq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hshift : ∑ k ∈ Finset.range (N + 1), r (k + 1) = ∑ k ∈ Finset.range (N + 1), r k := by
      have h1 := Finset.sum_range_succ' r (N + 1); have h2 := Finset.sum_range_succ r (N + 1); omega
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hadd
    change X.totalComplex.totalBettiNumber + ∑ k ∈ Finset.range (N + 1), r k +
      ∑ k ∈ Finset.range (N + 1), r (k + 1) =
      X.fixedComplex.totalBettiNumber + 2 * X.rhoComplex.totalBettiNumber at hadd; omega
  have hr_le : ∑ k ∈ Finset.range (N + 1), r k ≤ X.rhoComplex.totalBettiNumber :=
    Finset.sum_le_sum fun k _ => hrle k
  have hmod : X.fixedComplex.totalBettiNumber ≡ X.totalComplex.totalBettiNumber [MOD 2] := by
    rw [Nat.ModEq]; omega
  have heul_cong : ∀ (C : BoundedChainComplex (ZMod 2) N),
      C.eulerChar ≡ (C.totalBettiNumber : ℤ) [ZMOD 2] := fun C => by
    rw [eulerChar_eq_alternating_betti C, BoundedChainComplex.totalBettiNumber, Nat.cast_sum]
    classical
    induction (Finset.range (N + 1)) using Finset.induction with
    | empty => simp [Int.ModEq]
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]; refine Int.ModEq.add ?_ ih
      rw [Int.ModEq]; rcases neg_one_pow_eq_or ℤ a with hp | hp <;> rw [hp] <;> omega
  exact ⟨by omega, hmod, (heul_cong X.fixedComplex).trans
    ((Int.natCast_modEq_iff.mpr hmod).trans (heul_cong X.totalComplex).symm)⟩

/-- Mod-2 acyclic fixed-point theorem: if `X` is mod-2 acyclic (`totalBettiNumber = 1`), then
`X^τ` is mod-2 acyclic and nonempty. -/
theorem smithModTwo_acyclic_fixedPoint_nonempty {N : ℕ} (X : CellularInvolutionComplex N)
    (hacyc : X.totalComplex.totalBettiNumber = 1) :
    X.fixedComplex.totalBettiNumber = 1 ∧
      ∃ k ≤ N, Nonempty {c : X.cells k // X.sigma k c = c} := by
  obtain ⟨hineq, hmod, _⟩ := involutiveChainComplex_smithModTwo_inequality X
  rw [hacyc] at hineq hmod
  have hfix1 : X.fixedComplex.totalBettiNumber = 1 := by rw [Nat.ModEq] at hmod; omega
  refine ⟨hfix1, ?_⟩
  by_contra hnone; push Not at hnone
  have hzero : X.fixedComplex.totalBettiNumber = 0 := Finset.sum_eq_zero fun k hk => by
    have hE := hnone k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have : Subsingleton (X.fixedComplex.chain k) := ⟨fun _ _ => funext fun c => (hE.false c).elim⟩
    have : Subsingleton (X.fixedComplex.cycles k) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    have := X.fixedComplex.subsingleton_homology_of_cycles k
    exact Module.finrank_zero_of_subsingleton
  omega

/-! ## Hopf–Lefschetz Trace Formula and Rational Homology Disks -/
/-- A chain endomorphism of a bounded chain complex `C`. -/
structure ChainEndo {K : Type v} [Field K] {N : ℕ} (C : BoundedChainComplex K N) where
  /-- Degree-`k` linear endomorphism. -/
  map : ∀ k, C.chain k →ₗ[K] C.chain k
  /-- Commutativity with the differential. -/
  comm : ∀ k, (C.diff k).comp (map (k + 1)) = (map k).comp (C.diff k)
namespace ChainEndo
variable {K : Type v} [Field K] {N : ℕ} {C : BoundedChainComplex K N}
/-- Endomorphism induced on degree-`k` homology by `f`. -/
def inducedHomology (f : ChainEndo C) (k : ℕ) : C.Homology k →ₗ[K] C.Homology k :=
  inducedHomologyOfMap f.map f.comm k

/-- Action of `f.inducedHomology k` on `C.homologyMk k x`. -/
theorem inducedHomology_mk (f : ChainEndo C) (k : ℕ) (x : C.cycles k)
    (hx : f.map k x.1 ∈ C.cycles k) :
    f.inducedHomology k (C.homologyMk k x) = C.homologyMk k ⟨f.map k x.1, hx⟩ :=
  inducedHomologyOfMap_mk f.map f.comm k x hx
end ChainEndo
/-- The Lefschetz number `Λ(f) = ∑_{k=0}^N (-1)^k tr(H_k(f))`. -/
@[expose] noncomputable def lefschetzNumber {K : Type v} [Field K] {N : ℕ}
    {C : BoundedChainComplex K N} (f : ChainEndo C) : K :=
  ∑ k ∈ Finset.range (N + 1), (-1 : K) ^ k * LinearMap.trace K (C.Homology k) (f.inducedHomology k)

private theorem trace_eq_add_of_ses {K : Type v} [Field K]
    {A V Q : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup V] [Module K V]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    (i : A →ₗ[K] V) (p : V →ₗ[K] Q) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p) (fV : V →ₗ[K] V) (fA : A →ₗ[K] A)
    (fQ : Q →ₗ[K] Q) (hfi : fV.comp i = i.comp fA) (hfp : p.comp fV = fQ.comp p) :
    LinearMap.trace K V fV = LinearMap.trace K A fA + LinearMap.trace K Q fQ := by
  let bQ := Module.Free.chooseBasis K Q
  let s : Q →ₗ[K] V := bQ.constr K fun idx => Classical.choose (hp (bQ idx))
  have hps : p.comp s = LinearMap.id := bQ.ext fun idx => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
    exact Classical.choose_spec (hp (bQ idx))
  have hpi : ∀ a, p (i a) = 0 := fun a => by rw [← LinearMap.mem_ker, ← hex]; exact ⟨a, rfl⟩
  let iRng : A ≃ₗ[K] LinearMap.range i := LinearEquiv.ofInjective i hi
  let invA (v : V) (hv : v ∈ LinearMap.ker p) : A := iRng.symm ⟨v, hex.symm ▸ hv⟩
  have hinvA : ∀ v hv, i (invA v hv) = v := fun v hv =>
    congrArg Subtype.val (iRng.apply_symm_apply ⟨v, hex.symm ▸ hv⟩)
  have hker_sub : ∀ v, v - s (p v) ∈ LinearMap.ker p := fun v => by
    rw [LinearMap.mem_ker, map_sub, show p (s (p v)) = p v from LinearMap.congr_fun hps (p v),
      sub_self]
  let e : (A × Q) ≃ₗ[K] V :=
    { toFun := fun ⟨a, q⟩ => i a + s q
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by simp [map_add]; abel
      map_smul' := fun _ ⟨_, _⟩ => by simp [map_smul, smul_add]
      invFun := fun v => (invA (v - s (p v)) (hker_sub v), p v)
      left_inv := fun ⟨a, q⟩ => by
        have hpv : p (i a + s q) = q := by
          rw [map_add, hpi, show p (s q) = q from LinearMap.congr_fun hps q, zero_add]
        exact Prod.ext (hi <| by dsimp only; rw [hinvA _ (hker_sub _), hpv, add_sub_cancel_right])
          hpv
      right_inv := fun v => by simp only [hinvA, sub_add_cancel] }
  let g : (A × Q) →ₗ[K] (A × Q) := e.symm.conj fV
  let hQA : Q →ₗ[K] A :=
    { toFun := fun q => (g (0, q)).1
      map_add' := fun q1 q2 => by simpa using congrArg Prod.fst (g.map_add (0, q1) (0, q2))
      map_smul' := fun c q => by simpa using congrArg Prod.fst (g.map_smul c (0, q)) }
  have hg_eq : g = LinearMap.prodMap fA fQ +
      (LinearMap.inl K A Q).comp (hQA.comp (LinearMap.snd K A Q)) := by
    refine LinearMap.ext fun ⟨a, q⟩ => Prod.ext ?_ ?_
    · have ha : g (a, 0) = (fA a, 0) := e.injective <| by
        change e (e.symm (fV (i a + s 0))) = i (fA a) + s 0
        rw [e.apply_symm_apply, map_zero, add_zero, add_zero]; exact LinearMap.congr_fun hfi a
      have hsplit : g (a, q) = g (a, 0) + g (0, q) := by
        rw [← g.map_add]; congr 1; exact Prod.ext (add_zero a).symm (zero_add q).symm
      simpa [hQA, ha] using congrArg Prod.fst hsplit
    · simp only [LinearMap.add_apply, LinearMap.prodMap_apply, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearMap.inl_apply, Prod.snd_add, add_zero]
      change p (fV (i a + s q)) = fQ q
      rw [comp_eq hfp (i a + s q), map_add, hpi,
        show p (s q) = q from LinearMap.congr_fun hps q, zero_add]
  rw [← LinearMap.trace_conj' fV e.symm, show e.symm.conj fV = g from rfl, hg_eq, map_add,
    LinearMap.trace_prodMap',
    LinearMap.trace_comp_comm' (hQA.comp (LinearMap.snd K A Q)) (LinearMap.inl K A Q),
    show (hQA.comp (LinearMap.snd K A Q)).comp (LinearMap.inl K A Q) = 0 from
      LinearMap.ext fun _ => by simp, map_zero, add_zero]

/-- The Hopf–Lefschetz trace formula: `lefschetzNumber f` equals the alternating sum of chain
traces `∑_{k=0}^N (-1)^k tr(f.map k)`. -/
theorem hopfLefschetz_trace_eq {K : Type v} [Field K] {N : ℕ}
    {C : BoundedChainComplex K N} (f : ChainEndo C) :
    lefschetzNumber f =
      ∑ k ∈ Finset.range (N + 1), (-1 : K) ^ k * LinearMap.trace K (C.chain k) (f.map k) := by
  let fCyc (k : ℕ) : C.cycles k →ₗ[K] C.cycles k :=
    (f.map k).restrict fun _ hx => chainMap_mem_cycles f.map f.comm k hx
  let fBnd (k : ℕ) : C.boundaries k →ₗ[K] C.boundaries k :=
    (f.map k).restrict fun _ ⟨u, hu⟩ => ⟨f.map (k + 1) u, by rw [comp_eq (f.comm k) u, hu]⟩
  let tH (k : ℕ) : K := LinearMap.trace K (C.Homology k) (f.inducedHomology k)
  let tB (k : ℕ) : K := LinearMap.trace K (C.boundaries k) (fBnd k)
  let tV (k : ℕ) : K := LinearMap.trace K (C.chain k) (f.map k)
  let tZ (k : ℕ) : K := LinearMap.trace K (C.cycles k) (fCyc k)
  have h1 : ∀ k, tZ k = tB k + tH k := fun k => by
    let subB := (C.boundaries k).comap (C.cycles k).subtype
    let fSubB : subB →ₗ[K] subB := (fCyc k).restrict fun x ⟨u, hu⟩ => ⟨f.map (k + 1) u, by
      change C.diff k (f.map (k + 1) u) = f.map k x.1; rw [comp_eq (f.comm k) u, hu]; rfl⟩
    have hZ := trace_eq_add_of_ses subB.subtype (C.homologyMk k) subB.injective_subtype
      (C.homologyMk_surjective k) (by rw [Submodule.range_subtype, C.ker_homologyMk])
      (fCyc k) fSubB (f.inducedHomology k) (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
    let eB : subB ≃ₗ[K] C.boundaries k := (Submodule.equivSubtypeMap (C.cycles k) subB).trans
      (LinearEquiv.ofEq _ _ (by
        rw [Submodule.map_comap_eq, Submodule.range_subtype]
        exact inf_of_le_right (C.boundaries_le_cycles k)))
    exact hZ.trans (by rw [show LinearMap.trace K subB fSubB = tB k by
      rw [← LinearMap.trace_conj' fSubB eB]; rfl])
  have h2 : ∀ k, tV k = tZ k + (match k with | 0 => (0 : K) | m + 1 => tB m) := fun k => by
    cases k with
    | zero =>
      let e : C.cycles 0 ≃ₗ[K] C.chain 0 := LinearEquiv.ofTop (C.cycles 0) rfl
      dsimp only [tV, tZ]; rw [add_zero, ← LinearMap.trace_conj' (f.map 0) e.symm]; rfl
    | succ m =>
      let eQ : (C.chain (m + 1) ⧸ C.cycles (m + 1)) ≃ₗ[K] C.boundaries m :=
        (C.diff m).quotKerEquivRange
      let fQ := eQ.symm.conj (fBnd m)
      have hcommQ : (C.cycles (m + 1)).mkQ.comp (f.map (m + 1)) =
          fQ.comp (C.cycles (m + 1)).mkQ := LinearMap.ext fun x => eQ.injective <| Subtype.ext <| by
        simp only [LinearMap.comp_apply, fQ, LinearEquiv.conj_apply, LinearEquiv.symm_symm,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        exact LinearMap.congr_fun (f.comm m) x
      exact (trace_eq_add_of_ses (C.cycles (m + 1)).subtype (C.cycles (m + 1)).mkQ
        (C.cycles (m + 1)).injective_subtype (C.cycles (m + 1)).mkQ_surjective
        (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) (f.map (m + 1)) (fCyc (m + 1)) fQ
        (LinearMap.ext fun _ => rfl) hcommQ).trans (by rw [LinearMap.trace_conj' (fBnd m) eQ.symm])
  have hBtop : tB N = 0 := by
    have : Subsingleton (C.boundaries N) := by rw [boundaries_top_eq_bot C]; infer_instance
    dsimp only [tB]; rw [Subsingleton.elim (fBnd N) 0, map_zero]
  have hdiff : ∑ k ∈ Finset.range (N + 1), (-1 : K) ^ k * tV k - lefschetzNumber f =
      (-1 : K) ^ N * tB N := by
    rw [lefschetzNumber, ← Finset.sum_sub_distrib]
    calc ∑ k ∈ Finset.range (N + 1), ((-1 : K) ^ k * tV k - (-1 : K) ^ k * tH k)
        = ∑ k ∈ Finset.range (N + 1),
            ((-1 : K) ^ k * (match k with | 0 => (0 : K) | m + 1 => tB m) + (-1 : K) ^ k * tB k) :=
          Finset.sum_congr rfl fun k _ => by rw [h2 k, h1 k]; ring
      _ = (-1 : K) ^ N * tB N := alternating_telescope tB N
  rw [hBtop, mul_zero] at hdiff; exact (sub_eq_zero.mp hdiff).symm

/-- On a rational homology disk (`dim H_0 = 1`, `H_0(f) = id`, and `H_k = 0` for `k ≥ 1`),
`lefschetzNumber f = 1`. -/
theorem lefschetzNumber_eq_one_of_rationalHomologyDisk {N : ℕ}
    {C : BoundedChainComplex ℚ N} (f : ChainEndo C)
    (h0 : C.bettiNumber 0 = 1) (hid : f.inducedHomology 0 = LinearMap.id)
    (hpos : ∀ k ≥ 1, Subsingleton (C.Homology k)) : lefschetzNumber f = 1 := by
  rw [lefschetzNumber, Finset.sum_range_succ']
  have hsum0 : ∑ k ∈ Finset.range N,
      (-1 : ℚ) ^ (k + 1) * LinearMap.trace ℚ (C.Homology (k + 1)) (f.inducedHomology (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      have := hpos (k + 1) (Nat.succ_pos k)
      rw [Subsingleton.elim (f.inducedHomology (k + 1)) 0, map_zero, mul_zero]
  rw [hsum0, zero_add, pow_zero, one_mul, hid, LinearMap.trace_id,
    show Module.finrank ℚ (C.Homology 0) = 1 from h0]; norm_num

/-- Linear permutation operator `v ↦ v ∘ σ` on `α → K`. -/
@[expose] def involutionLinearMap (K : Type v) [Field K] {α : Type u} (σ : α → α) :
    (α → K) →ₗ[K] (α → K) where
  toFun v c := v (σ c); map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluation of `involutionLinearMap`. -/
@[simp] theorem involutionLinearMap_apply (K : Type v) [Field K] {α : Type u}
    (σ : α → α) (v : α → K) (c : α) : involutionLinearMap K σ v c = v (σ c) := rfl

/-- Trace of `v ↦ v ∘ σ` on `α → K` equals the number of fixed points of `σ` cast into `K`. -/
theorem trace_involutionLinearMap (K : Type v) [Field K] {α : Type u}
    [Fintype α] [DecidableEq α] (σ : α → α) :
    LinearMap.trace K (α → K) (involutionLinearMap K σ) =
      (Fintype.card {c : α // σ c = c} : K) := by
  classical
  let b := Pi.basisFun K α
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace, Fintype.card_subtype]
  calc ∑ c : α, Matrix.diag (LinearMap.toMatrix b b (involutionLinearMap K σ)) c
      = ∑ c : α, (if σ c = c then (1 : K) else 0) := Finset.sum_congr rfl fun c _ => by
          rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
            involutionLinearMap_apply, Pi.basisFun_apply]
          exact Pi.single_apply c (1 : K) (σ c)
    _ = ((Finset.univ.filter (fun c : α => σ c = c)).card : K) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- A finite rational cellular complex equipped with an equivariant involution `sigma`. -/
structure RationalCellularInvolution (N : ℕ) where
  /-- Type of `k`-cells. -/
  cells : ℕ → Type u
  /-- Finiteness of `cells k`. -/
  [fintype : ∀ k, Fintype (cells k)]
  /-- Decidable equality on `cells k`. -/
  [decidableEq : ∀ k, DecidableEq (cells k)]
  /-- Cells vanish strictly above degree `N`. -/
  vanish : ∀ k, N < k → IsEmpty (cells k)
  /-- Cellular involution on `k`-cells. -/
  sigma : ∀ k, cells k → cells k
  /-- `sigma k` is an involution. -/
  sigma_involutive : ∀ k c, sigma k (sigma k c) = c
  /-- Rational boundary differential. -/
  diff : ∀ k, (cells (k + 1) → ℚ) →ₗ[ℚ] (cells k → ℚ)
  /-- Consecutive differentials compose to zero. -/
  diff_comp_diff : ∀ k, (diff k).comp (diff (k + 1)) = 0
  /-- Equivariance of `diff` with `sigma`. -/
  diff_comm_tau :
    ∀ k (v : cells (k + 1) → ℚ) (c : cells k),
      diff k (fun d => v (sigma (k + 1) d)) c = diff k v (sigma k c)
attribute [instance] RationalCellularInvolution.fintype RationalCellularInvolution.decidableEq
namespace RationalCellularInvolution
variable {N : ℕ}
/-- Total rational chain complex `C_*(X; ℚ)`. -/
@[expose] def totalComplex (X : RationalCellularInvolution N) : BoundedChainComplex ℚ N where
  chain k := X.cells k → ℚ; diff := X.diff; diff_comp_diff := X.diff_comp_diff
  vanish k hk := ⟨fun _ _ => funext fun c => ((X.vanish k hk).false c).elim⟩

/-- Chain endomorphism `τ` induced by the involution on `X.totalComplex`. -/
@[expose] def involutionEndo (X : RationalCellularInvolution N) : ChainEndo X.totalComplex where
  map k := involutionLinearMap ℚ (X.sigma k)
  comm k := LinearMap.ext fun v => funext fun c => X.diff_comm_tau k v c

/-- Fixed-point Euler characteristic `χ(X^τ) = ∑_{k=0}^N (-1)^k |Fix_k(σ)|`. -/
@[expose] def fixedEulerChar (X : RationalCellularInvolution N) : ℤ :=
  ∑ k ∈ Finset.range (N + 1),
    (-1 : ℤ) ^ k * (Fintype.card {c : X.cells k // X.sigma k c = c} : ℤ)
end RationalCellularInvolution
/-- Degree-`k` trace of the rational cellular involution equals the number of fixed `k`-cells. -/
theorem rationalCellularInvolution_trace_eq {N : ℕ} (X : RationalCellularInvolution N) (k : ℕ) :
    LinearMap.trace ℚ (X.totalComplex.chain k) (X.involutionEndo.map k) =
      (Fintype.card {c : X.cells k // X.sigma k c = c} : ℚ) :=
  trace_involutionLinearMap ℚ (X.sigma k)

/-- The Lefschetz number of a rational cellular involution equals `χ(X^τ)`. -/
theorem rationalCellularInvolution_lefschetz_eq_fixedEulerChar {N : ℕ}
    (X : RationalCellularInvolution N) :
    lefschetzNumber X.involutionEndo = (X.fixedEulerChar : ℚ) := by
  rw [hopfLefschetz_trace_eq, RationalCellularInvolution.fixedEulerChar, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rationalCellularInvolution_trace_eq X k, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]

/-- Any cellular involution on a rational homology disk acting trivially on `H_0` satisfies
`χ(X^τ) = 1` and has a nonempty fixed-point set. -/
theorem rationalHomologyDisk_involution_fixedPoint_nonempty {N : ℕ}
    (X : RationalCellularInvolution N) (h0 : X.totalComplex.bettiNumber 0 = 1)
    (hid : X.involutionEndo.inducedHomology 0 = LinearMap.id)
    (hpos : ∀ k ≥ 1, Subsingleton (X.totalComplex.Homology k)) :
    X.fixedEulerChar = 1 ∧ ∃ k ≤ N, Nonempty {c : X.cells k // X.sigma k c = c} := by
  have hl := lefschetzNumber_eq_one_of_rationalHomologyDisk X.involutionEndo h0 hid hpos
  rw [rationalCellularInvolution_lefschetz_eq_fixedEulerChar] at hl
  have hchi : X.fixedEulerChar = 1 := by exact_mod_cast hl
  refine ⟨hchi, ?_⟩
  by_contra hnone; push Not at hnone
  have hzero : X.fixedEulerChar = 0 := Finset.sum_eq_zero fun k hk => by
    have : IsEmpty {c : X.cells k // X.sigma k c = c} :=
      hnone k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    simp [Fintype.card_eq_zero]
  omega

/-! ## Symmetric Balanced 2-Generator Mazur Link-Group Presentations -/
/-- Involutive automorphism of `FreeGroup (Fin 2)` swapping `FreeGroup.of 0` and
`FreeGroup.of 1`. -/
def swapFreeGen : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
  FreeGroup.freeGroupCongr (Equiv.swap (0 : Fin 2) 1)

/-- `swapFreeGen` maps generator `0` to generator `1`. -/
@[simp] theorem swapFreeGen_of_zero : swapFreeGen (FreeGroup.of 0) = FreeGroup.of 1 :=
  congrArg FreeGroup.of (Equiv.swap_apply_left 0 1)

/-- `swapFreeGen` maps generator `1` to generator `0`. -/
@[simp] theorem swapFreeGen_of_one : swapFreeGen (FreeGroup.of 1) = FreeGroup.of 0 :=
  congrArg FreeGroup.of (Equiv.swap_apply_right 0 1)

/-- `swapFreeGen` is self-inverse as a group equivalence. -/
@[simp] theorem swapFreeGen_trans_self :
    swapFreeGen.trans swapFreeGen = MulEquiv.refl (FreeGroup (Fin 2)) :=
  MulEquiv.toMonoidHom_injective <| FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp

/-- `swapFreeGen` is pointwise involutive. -/
@[simp] theorem swapFreeGen_involutive (w : FreeGroup (Fin 2)) :
    swapFreeGen (swapFreeGen w) = w := DFunLike.congr_fun swapFreeGen_trans_self w

/-- Symmetric balanced 2-generator, 2-relator set `{(a⁻¹ w), (b⁻¹ σ(w))}`. -/
@[expose] def mazurRelators (w : FreeGroup (Fin 2)) : Set (FreeGroup (Fin 2)) :=
  {(FreeGroup.of 0)⁻¹ * w, (FreeGroup.of 1)⁻¹ * swapFreeGen w}

/-- Symmetrically presented balanced 2-generator group associated to `w`. -/
@[expose] def MazurGroup (w : FreeGroup (Fin 2)) : Type := PresentedGroup (mazurRelators w)

instance instGroupMazurGroup (w : FreeGroup (Fin 2)) : Group (MazurGroup w) :=
  inferInstanceAs (Group (PresentedGroup (mazurRelators w)))

private theorem swapFreeGen_maps_mazurRelators (w : FreeGroup (Fin 2)) :
    (mazurRelators w).MapsTo swapFreeGen (mazurRelators w) := by
  rintro r (rfl | rfl) <;> simp [mazurRelators, map_mul, map_inv]

/-- Order-2 group involution on `MazurGroup w` exchanging the two canonical generators. -/
def mazurGroupInvolution (w : FreeGroup (Fin 2)) : MazurGroup w ≃* MazurGroup w :=
  let φ : MazurGroup w →* MazurGroup w :=
    PresentedGroup.map swapFreeGen.toMonoidHom (swapFreeGen_maps_mazurRelators w)
  have hφ : ∀ x : MazurGroup w, φ (φ x) = x := fun x => by
    induction x using PresentedGroup.induction_on with
    | H z =>
      change PresentedGroup.mk _ (swapFreeGen (swapFreeGen z)) = _; rw [swapFreeGen_involutive]
  ⟨⟨φ, φ, hφ, hφ⟩, φ.map_mul⟩

/-- `mazurGroupInvolution` is an order-2 involution. -/
@[simp] theorem mazurGroupInvolution_trans_self (w : FreeGroup (Fin 2)) :
    (mazurGroupInvolution w).trans (mazurGroupInvolution w) = MulEquiv.refl (MazurGroup w) := by
  ext x; simp only [MulEquiv.trans_apply, MulEquiv.refl_apply]
  induction x using PresentedGroup.induction_on with
  | H z =>
    unfold mazurGroupInvolution; change PresentedGroup.mk _ (swapFreeGen (swapFreeGen z)) = _
    rw [swapFreeGen_involutive]

/-- `mazurGroupInvolution` maps generator `0` to generator `1`. -/
@[simp] theorem mazurGroupInvolution_of_zero (w : FreeGroup (Fin 2)) :
    mazurGroupInvolution w (PresentedGroup.of (rels := mazurRelators w) 0) =
      PresentedGroup.of (rels := mazurRelators w) 1 := by
  unfold mazurGroupInvolution; change PresentedGroup.mk _ (swapFreeGen (FreeGroup.of 0)) = _
  rw [swapFreeGen_of_zero]; rfl

/-- `mazurGroupInvolution` maps generator `1` to generator `0`. -/
@[simp] theorem mazurGroupInvolution_of_one (w : FreeGroup (Fin 2)) :
    mazurGroupInvolution w (PresentedGroup.of (rels := mazurRelators w) 1) =
      PresentedGroup.of (rels := mazurRelators w) 0 := by
  unfold mazurGroupInvolution; change PresentedGroup.mk _ (swapFreeGen (FreeGroup.of 1)) = _
  rw [swapFreeGen_of_one]; rfl

private def wordExponentHom : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift ![Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)),
    Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))]

/-- Homomorphic exponent pair `(m, n) ∈ ℤ × ℤ` of `w : FreeGroup (Fin 2)`. -/
def wordExponentPair (w : FreeGroup (Fin 2)) : ℤ × ℤ := Multiplicative.toAdd (wordExponentHom w)

/-- `wordExponentPair 1 = (0, 0)`. -/
@[simp] theorem wordExponentPair_one : wordExponentPair 1 = (0, 0) := map_one wordExponentHom

/-- `wordExponentPair (FreeGroup.of 0) = (1, 0)`. -/
@[simp] theorem wordExponentPair_of_zero : wordExponentPair (FreeGroup.of 0) = (1, 0) := by
  unfold wordExponentPair; simp [wordExponentHom]

/-- `wordExponentPair (FreeGroup.of 1) = (0, 1)`. -/
@[simp] theorem wordExponentPair_of_one : wordExponentPair (FreeGroup.of 1) = (0, 1) := by
  unfold wordExponentPair; simp [wordExponentHom]

/-- `wordExponentPair` is additive under word multiplication. -/
@[simp] theorem wordExponentPair_mul (u v : FreeGroup (Fin 2)) :
    wordExponentPair (u * v) = wordExponentPair u + wordExponentPair v :=
  map_mul wordExponentHom u v

/-- `wordExponentPair` negates under word inversion. -/
@[simp] theorem wordExponentPair_inv (u : FreeGroup (Fin 2)) :
    wordExponentPair u⁻¹ = -wordExponentPair u := map_inv wordExponentHom u

/-- Swapping generators swaps the components of `wordExponentPair`. -/
@[simp] theorem wordExponentPair_swapFreeGen (w : FreeGroup (Fin 2)) :
    wordExponentPair (swapFreeGen w) = ((wordExponentPair w).2, (wordExponentPair w).1) := by
  let swapMul : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    AddMonoidHom.toMultiplicative ⟨⟨fun p => (p.2, p.1), rfl⟩, fun _ _ => rfl⟩
  have heq : wordExponentHom.comp swapFreeGen.toMonoidHom = swapMul.comp wordExponentHom :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [wordExponentHom, swapMul]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun heq w)

private theorem abGroup_lift_eq_zpow {A : Type*} [CommGroup A] (x y : A) (w : FreeGroup (Fin 2)) :
    FreeGroup.lift ![x, y] w = x ^ (wordExponentPair w).1 * y ^ (wordExponentPair w).2 := by
  let ψ : Multiplicative (ℤ × ℤ) →* A :=
    { toFun := fun p => x ^ (Multiplicative.toAdd p).1 * y ^ (Multiplicative.toAdd p).2
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact (mul_mul_mul_comm (x ^ (Multiplicative.toAdd p).1) (y ^ (Multiplicative.toAdd p).2)
          (x ^ (Multiplicative.toAdd q).1) (y ^ (Multiplicative.toAdd q).2)).symm }
  have heq : FreeGroup.lift ![x, y] = ψ.comp wordExponentHom :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [wordExponentHom, ψ]
  exact DFunLike.congr_fun heq w

private theorem not_subsingleton_of_det_zero_in_ring {R : Type} [CommRing R] [Nontrivial R]
    (w : FreeGroup (Fin 2))
    (hdet : (((wordExponentPair w).1 - 1 : ℤ) ^ 2 - (wordExponentPair w).2 ^ 2 : R) = 0) :
    ¬ Subsingleton (Group.Abelianization (MazurGroup w)) := by
  intro hsub; set m : ℤ := (wordExponentPair w).1; set n : ℤ := (wordExponentPair w).2
  have hcontra : ∀ (x y : R), (m - 1 : R) * x + (n : R) * y = 0 →
      (n : R) * x + (m - 1 : R) * y = 0 → x ≠ 0 ∨ y ≠ 0 → False := fun x y h1 h2 hne => by
    have hrels : ∀ r ∈ mazurRelators w,
        FreeGroup.lift ![Multiplicative.ofAdd x, Multiplicative.ofAdd y] r = 1 := by
      rintro r (rfl | rfl) <;>
        rw [map_mul, map_inv, FreeGroup.lift_apply_of, abGroup_lift_eq_zpow]
      · apply Multiplicative.toAdd.injective
        simp only [Matrix.cons_val_zero, toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd,
          toAdd_one, zsmul_eq_mul]; linear_combination h1
      · rw [wordExponentPair_swapFreeGen]; apply Multiplicative.toAdd.injective
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, toAdd_mul, toAdd_inv,
          toAdd_zpow, toAdd_ofAdd, toAdd_one, zsmul_eq_mul]; linear_combination h2
    let ψ : Group.Abelianization (MazurGroup w) →* Multiplicative R :=
      Group.Abelianization.lift (PresentedGroup.toGroup hrels)
    have hgen : ∀ i : Fin 2,
        (![Multiplicative.ofAdd x, Multiplicative.ofAdd y] i : Multiplicative R) = 1 := fun i => by
      have h := congrArg ψ (@Subsingleton.elim _ hsub
        (Group.Abelianization.of (PresentedGroup.of (rels := mazurRelators w) i)) 1)
      have hval : ψ (Group.Abelianization.of (PresentedGroup.of (rels := mazurRelators w) i)) =
          ![Multiplicative.ofAdd x, Multiplicative.ofAdd y] i := by
        change (Group.Abelianization.lift (PresentedGroup.toGroup hrels))
          (Group.Abelianization.of (PresentedGroup.of (rels := mazurRelators w) i)) = _
        rw [Group.Abelianization.lift_apply_of, PresentedGroup.toGroup.of]
      rw [hval, map_one] at h; exact h
    exact hne.elim (· (congrArg Multiplicative.toAdd (hgen 0)))
      (· (congrArg Multiplicative.toAdd (hgen 1)))
  by_cases hzero : (n : R) = 0 ∧ (m - 1 : R) = 0
  · exact hcontra 1 0 (by simp [hzero.2]) (by simp [hzero.1]) (Or.inl one_ne_zero)
  · refine hcontra (n : R) (-(m - 1 : R)) (by ring) ?_ ?_
    · have hring : (n : R) * (n : R) + (m - 1 : R) * -(m - 1 : R) =
          -(((m - 1 : ℤ) ^ 2 - (n : ℤ) ^ 2 : R)) := by push_cast; ring
      rw [hring, hdet, neg_zero]
    · by_contra hboth; push Not at hboth; exact hzero ⟨hboth.1, neg_eq_zero.mp hboth.2⟩

private theorem zpow_det_eq_one {A : Type*} [CommGroup A] {p q : ℤ} {x y : A}
    (h1 : x ^ p * y ^ q = 1) (h2 : x ^ q * y ^ p = 1) : x ^ (p ^ 2 - q ^ 2) = 1 := by
  have hprod := congrArg₂ (· * ·) (congrArg (· ^ p) h1) (congrArg (· ^ (-q)) h2)
  simp only [one_zpow, mul_one, mul_zpow, ← zpow_mul] at hprod
  rw [mul_assoc, mul_left_comm (y ^ (q * p)), ← mul_assoc, ← zpow_add, ← zpow_add] at hprod
  rwa [show q * p + p * -q = 0 by ring, zpow_zero, mul_one,
    show p * p + q * -q = p ^ 2 - q ^ 2 by ring] at hprod

/-- A symmetric balanced 2-generator Mazur presentation has trivial abelianization iff
`det [[m - 1, n], [n, m - 1]] = (m - 1)² - n²` is a unit in `ℤ`. -/
theorem mazurTwoGenerator_balancedPerfectAbelianization (w : FreeGroup (Fin 2)) :
    Subsingleton (Group.Abelianization (MazurGroup w)) ↔
      IsUnit (((wordExponentPair w).1 - 1) ^ 2 - (wordExponentPair w).2 ^ 2) := by
  set m : ℤ := (wordExponentPair w).1; set n : ℤ := (wordExponentPair w).2
  set Δ : ℤ := (m - 1) ^ 2 - n ^ 2
  constructor
  · intro hsub; by_contra hnu
    by_cases hΔ : Δ = 0
    · exact not_subsingleton_of_det_zero_in_ring (R := ℤ) w hΔ hsub
    · have hgt : 1 < Δ.natAbs := by
        have hne1 : Δ.natAbs ≠ 1 := fun h => hnu <|
          (Int.natAbs_eq_iff.mp h).elim (· ▸ isUnit_one) (· ▸ isUnit_neg_one)
        have hne0 : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ; omega
      let p : ℕ := Δ.natAbs.minFac
      have : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
      have hdet : ((m - 1 : ℤ) ^ 2 - (n : ℤ) ^ 2 : ZMod p) = 0 := by
        simpa [Δ] using (ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mpr
          (Int.natCast_dvd.mpr (Nat.minFac_dvd _))
      exact not_subsingleton_of_det_zero_in_ring (R := ZMod p) w hdet hsub
  · intro hunit
    let a : Group.Abelianization (MazurGroup w) :=
      Group.Abelianization.of (PresentedGroup.of (rels := mazurRelators w) 0)
    let b : Group.Abelianization (MazurGroup w) :=
      Group.Abelianization.of (PresentedGroup.of (rels := mazurRelators w) 1)
    have hcomp : ∀ u : FreeGroup (Fin 2),
        Group.Abelianization.of (PresentedGroup.mk (mazurRelators w) u) =
          a ^ (wordExponentPair u).1 * b ^ (wordExponentPair u).2 := fun u => by
      have heq : Group.Abelianization.of.comp (PresentedGroup.mk (mazurRelators w)) =
          FreeGroup.lift ![a, b] := FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> rfl
      rw [← abGroup_lift_eq_zpow a b u, ← heq]; rfl
    have hrel1 : a ^ (m - 1) * b ^ n = 1 := by
      have h1 : Group.Abelianization.of
          (PresentedGroup.mk (mazurRelators w) ((FreeGroup.of 0)⁻¹ * w)) = 1 := by
        rw [PresentedGroup.one_of_mem (by simp [mazurRelators]), map_one]
      rw [hcomp] at h1
      simp only [wordExponentPair_mul, wordExponentPair_inv, wordExponentPair_of_zero,
        Prod.fst_add, Prod.fst_neg, Prod.snd_add, Prod.snd_neg, neg_zero, zero_add] at h1
      rwa [show -1 + m = m - 1 by ring] at h1
    have hrel2 : a ^ n * b ^ (m - 1) = 1 := by
      have h1 : Group.Abelianization.of
          (PresentedGroup.mk (mazurRelators w) ((FreeGroup.of 1)⁻¹ * swapFreeGen w)) = 1 := by
        rw [PresentedGroup.one_of_mem (by simp [mazurRelators]), map_one]
      rw [hcomp] at h1
      simp only [wordExponentPair_mul, wordExponentPair_inv, wordExponentPair_of_one,
        wordExponentPair_swapFreeGen, Prod.fst_add, Prod.fst_neg, Prod.snd_add, Prod.snd_neg,
        neg_zero, zero_add] at h1
      rwa [show -1 + m = m - 1 by ring] at h1
    have haΔ : a ^ Δ = 1 := zpow_det_eq_one hrel1 hrel2
    have hbΔ : b ^ Δ = 1 := zpow_det_eq_one (by rwa [mul_comm]) (by rwa [mul_comm])
    have ha1 : a = 1 := by
      rcases Int.isUnit_iff.mp hunit with h | h <;> rw [h] at haΔ <;> simpa using haΔ
    have hb1 : b = 1 := by
      rcases Int.isUnit_iff.mp hunit with h | h <;> rw [h] at hbΔ <;> simpa using hbΔ
    have htriv : ∀ g : Group.Abelianization (MazurGroup w), g = 1 := fun g => by
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
      induction u using PresentedGroup.induction_on with
      | H z =>
        change Group.Abelianization.of (PresentedGroup.mk (mazurRelators w) z) = 1
        simp only [hcomp, ha1, hb1, one_zpow, mul_one]; rfl
    exact ⟨fun x y => by rw [htriv x, htriv y]⟩

/-- Explicit 4-case classification of `mazurTwoGenerator_balancedPerfectAbelianization`. -/
theorem mazurTwoGenerator_balancedPerfectAbelianization_iff_cases (w : FreeGroup (Fin 2)) :
    Subsingleton (Group.Abelianization (MazurGroup w)) ↔
      wordExponentPair w = (2, 0) ∨ wordExponentPair w = (0, 0) ∨
        wordExponentPair w = (1, 1) ∨ wordExponentPair w = (1, -1) := by
  rw [mazurTwoGenerator_balancedPerfectAbelianization w]; rcases wordExponentPair w with ⟨m, n⟩
  simp only [Prod.mk.injEq, Int.isUnit_iff,
    show (m - 1) ^ 2 - n ^ 2 = (m - 1 - n) * (m - 1 + n) by ring]
  constructor
  · rintro (h1 | hm1)
    · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hneg : (m - 1 - n) * (-(m - 1 + n)) = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hneg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ## Non-Vacuity and Sharpness Witnesses -/
private theorem betti0_sub_betti1_eq_eulerChar {K : Type v} [Field K]
    (C : BoundedChainComplex K 1) :
    (C.bettiNumber 0 : ℤ) - (C.bettiNumber 1 : ℤ) = C.eulerChar := by
  have heul := eulerChar_eq_alternating_betti C
  rw [Finset.sum_range_succ, Finset.sum_range_one] at heul
  simp only [pow_zero, one_mul, pow_one, neg_mul, one_mul] at heul; linarith

private abbrev intervalCells : ℕ → Type | 0 => Fin 3 | 1 => Fin 2 | _ + 2 => PEmpty

private abbrev intervalSigma : ∀ k, intervalCells k → intervalCells k
  | 0 => fun i => ⟨2 - i.1, by omega⟩ | 1 => fun i => ⟨1 - i.1, by omega⟩ | _ + 2 => PEmpty.elim

private theorem intervalSigma_inv : ∀ k c, intervalSigma k (intervalSigma k c) = c
  | 0, c => by fin_cases c <;> rfl | 1, c => by fin_cases c <;> rfl | _ + 2, c => PEmpty.elim c

private def intervalDiff0 : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun f := ![f 0, f 0 + f 1, f 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_add]

/-- Subdivided interval `[-1, 1]` with reflection involution `x ↦ -x` over `𝔽₂`. -/
def intervalInvolution : CellularInvolutionComplex.{0} 1 where
  cells := intervalCells
  fintype | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  decidableEq | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  vanish | 0, _ => by omega | 1, _ => by omega | _ + 2, _ => PEmpty.instIsEmpty
  sigma := intervalSigma; sigma_involutive := intervalSigma_inv
  diff | 0 => intervalDiff0 | _ + 1 => 0
  diff_comp_diff | 0 => LinearMap.ext fun _ => by simp | _ + 1 => LinearMap.ext fun _ => by simp
  diff_comm_tau | 0, _, c => by fin_cases c <;> simp [intervalSigma, intervalDiff0, add_comm]
                | _ + 1, _, _ => rfl
  fixed_subcomplex
    | 0, v, hv, c, _ => by
      have h0 : v 0 = 0 := hv 0 (by decide); have h1 : v 1 = 0 := hv 1 (by decide)
      fin_cases c <;> simp [intervalDiff0, h0, h1]
    | _ + 1, _, _, _, _ => rfl

/-- `intervalInvolution` is mod-2 acyclic (`totalBettiNumber = 1`). -/
theorem intervalInvolution_totalBetti_eq_one :
    intervalInvolution.totalComplex.totalBettiNumber = 1 := by
  have hker : LinearMap.ker intervalDiff0 = ⊥ := by
    rw [eq_bot_iff]; intro f hf; ext i; fin_cases i
    · exact congr_fun (LinearMap.mem_ker.mp hf) 0
    · exact congr_fun (LinearMap.mem_ker.mp hf) 2
  have h1 : intervalInvolution.totalComplex.bettiNumber 1 = 0 := by
    have : Subsingleton (intervalInvolution.totalComplex.cycles 1) := by
      change Subsingleton (LinearMap.ker intervalDiff0); rw [hker]; infer_instance
    have := intervalInvolution.totalComplex.subsingleton_homology_of_cycles 1
    exact Module.finrank_zero_of_subsingleton
  have hval : intervalInvolution.totalComplex.eulerChar = 1 := by
    rw [BoundedChainComplex.eulerChar, Finset.sum_range_succ, Finset.sum_range_one]
    change (-1 : ℤ) ^ 0 * (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) : ℤ) +
      (-1 : ℤ) ^ 1 * (Module.finrank (ZMod 2) (Fin 2 → ZMod 2) : ℤ) = 1; simp
  have hb0 : intervalInvolution.totalComplex.bettiNumber 0 = 1 := by
    have := betti0_sub_betti1_eq_eulerChar intervalInvolution.totalComplex; omega
  rw [BoundedChainComplex.totalBettiNumber, Finset.sum_range_succ, Finset.sum_range_one, hb0, h1]

/-- Mod-2 acyclic fixed-point witness on `intervalInvolution`. -/
theorem intervalInvolution_fixed_witness :
    intervalInvolution.fixedComplex.totalBettiNumber = 1 ∧
      ∃ k ≤ 1, Nonempty {c : intervalInvolution.cells k // intervalInvolution.sigma k c = c} :=
  smithModTwo_acyclic_fixedPoint_nonempty intervalInvolution intervalInvolution_totalBetti_eq_one

private def antipodalDiff0 : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun f := ![f 0 + f 1, f 0 + f 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_add]

/-- Antipodal involution on `S¹` over `𝔽₂` (`X^τ = ∅`, `0 ≤ 2`, `0 ≡ 2 [MOD 2]`). -/
def antipodalCircleInvolution : CellularInvolutionComplex.{0} 1 where
  cells | 0 => Fin 2 | 1 => Fin 2 | _ + 2 => PEmpty
  fintype | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  decidableEq | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  vanish | 0, _ => by omega | 1, _ => by omega | _ + 2, _ => PEmpty.instIsEmpty
  sigma | 0 => fun i => ⟨1 - i.1, by omega⟩ | 1 => fun i => ⟨1 - i.1, by omega⟩
        | _ + 2 => PEmpty.elim
  sigma_involutive | 0, c => by fin_cases c <;> rfl | 1, c => by fin_cases c <;> rfl
                   | _ + 2, c => PEmpty.elim c
  diff | 0 => antipodalDiff0 | _ + 1 => 0
  diff_comp_diff | 0 => LinearMap.ext fun _ => by simp | _ + 1 => LinearMap.ext fun _ => by simp
  diff_comm_tau | 0, _, c => by fin_cases c <;> simp [antipodalDiff0, add_comm] | _ + 1, _, _ => rfl
  fixed_subcomplex
    | 0, v, hv, c, _ => by
      have h0 : v 0 = 0 := hv 0 (by decide); have h1 : v 1 = 0 := hv 1 (by decide)
      fin_cases c <;> simp [antipodalDiff0, h0, h1]
    | _ + 1, _, _, _, _ => rfl

/-- Sharpness witness: `antipodalCircleInvolution` has `X^τ = ∅`, `0 ≤ 2`, and `0 ≡ 2 [MOD 2]`. -/
theorem antipodalCircleInvolution_sharpness :
    antipodalCircleInvolution.fixedComplex.totalBettiNumber = 0 ∧
      antipodalCircleInvolution.totalComplex.totalBettiNumber = 2 ∧
      (∀ k, IsEmpty {c : antipodalCircleInvolution.cells k //
        antipodalCircleInvolution.sigma k c = c}) := by
  have hempty : ∀ k, IsEmpty {c : antipodalCircleInvolution.cells k //
      antipodalCircleInvolution.sigma k c = c} := fun k => ⟨fun ⟨c, hc⟩ => by
    unfold antipodalCircleInvolution at c hc
    rcases k with _ | _ | m
    · fin_cases c <;> simp_all
    · fin_cases c <;> simp_all
    · exact PEmpty.elim c⟩
  have hfix0 : antipodalCircleInvolution.fixedComplex.totalBettiNumber = 0 :=
    Finset.sum_eq_zero fun k _ => by
      have hE := hempty k
      have : Subsingleton (antipodalCircleInvolution.fixedComplex.chain k) :=
        ⟨fun _ _ => funext fun c => (hE.false c).elim⟩
      have : Subsingleton (antipodalCircleInvolution.fixedComplex.cycles k) :=
        ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
      have := antipodalCircleInvolution.fixedComplex.subsingleton_homology_of_cycles k
      exact Module.finrank_zero_of_subsingleton
  have hrng : Module.finrank (ZMod 2) (LinearMap.range antipodalDiff0) = 1 := by
    let v0 : Fin 2 → ZMod 2 := ![1, 1]
    rw [show LinearMap.range antipodalDiff0 = Submodule.span (ZMod 2) {v0} from le_antisymm
      (by rintro _ ⟨f, rfl⟩; rw [Submodule.mem_span_singleton]
          exact ⟨f 0 + f 1, by ext i; fin_cases i <;> simp [antipodalDiff0, v0]⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨![1, 0], by ext i; fin_cases i <;> rfl⟩)]
    exact finrank_span_singleton (by decide : v0 ≠ 0)
  have hker : Module.finrank (ZMod 2) (antipodalCircleInvolution.totalComplex.cycles 1) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker antipodalDiff0
    have hdom : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := by simp
    change Module.finrank (ZMod 2) (LinearMap.ker antipodalDiff0) = 1; omega
  have hb1 : antipodalCircleInvolution.totalComplex.bettiNumber 1 = 1 := by
    have hrel := betti_add_boundaries_eq_cycles antipodalCircleInvolution.totalComplex 1
    rw [boundaries_top_eq_bot, finrank_bot, add_zero, hker] at hrel; exact hrel
  have hval : antipodalCircleInvolution.totalComplex.eulerChar = 0 := by
    rw [BoundedChainComplex.eulerChar, Finset.sum_range_succ, Finset.sum_range_one]
    change (-1 : ℤ) ^ 0 * (Module.finrank (ZMod 2) (Fin 2 → ZMod 2) : ℤ) +
      (-1 : ℤ) ^ 1 * (Module.finrank (ZMod 2) (Fin 2 → ZMod 2) : ℤ) = 0; simp
  have hb0 : antipodalCircleInvolution.totalComplex.bettiNumber 0 = 1 := by
    have := betti0_sub_betti1_eq_eulerChar antipodalCircleInvolution.totalComplex; omega
  exact ⟨hfix0, by rw [BoundedChainComplex.totalBettiNumber, Finset.sum_range_succ,
    Finset.sum_range_one, hb0, hb1], hempty⟩

private def rationalIntervalDiff0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun f := ![-f 0, f 0 + f 1, -f 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_add]

/-- Rational cellular involution on `[-1, 1]` with `x ↦ -x` and edges oriented toward `0`. -/
def rationalIntervalInvolution : RationalCellularInvolution.{0} 1 where
  cells := intervalCells
  fintype | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  decidableEq | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  vanish | 0, _ => by omega | 1, _ => by omega | _ + 2, _ => PEmpty.instIsEmpty
  sigma := intervalSigma; sigma_involutive := intervalSigma_inv
  diff | 0 => rationalIntervalDiff0 | _ + 1 => 0
  diff_comp_diff | 0 => LinearMap.ext fun _ => by simp | _ + 1 => LinearMap.ext fun _ => by simp
  diff_comm_tau
    | 0, _, c => by fin_cases c <;> simp [intervalSigma, rationalIntervalDiff0, add_comm]
    | _ + 1, _, _ => rfl

/-- Rational homology disk Lefschetz witness (`Λ(τ) = 1`, `χ(X^τ) = 1`, fixed point `{0}`). -/
theorem rationalIntervalInvolution_lefschetz_witness :
    lefschetzNumber rationalIntervalInvolution.involutionEndo = 1 ∧
      rationalIntervalInvolution.fixedEulerChar = 1 ∧
      ∃ k ≤ 1, Nonempty {c : rationalIntervalInvolution.cells k //
        rationalIntervalInvolution.sigma k c = c} := by
  have hker : LinearMap.ker rationalIntervalDiff0 = ⊥ := by
    rw [eq_bot_iff]; intro f hf; ext i; fin_cases i
    · exact neg_eq_zero.mp (congr_fun (LinearMap.mem_ker.mp hf) 0)
    · exact neg_eq_zero.mp (congr_fun (LinearMap.mem_ker.mp hf) 2)
  have hpos : ∀ k ≥ 1, Subsingleton (rationalIntervalInvolution.totalComplex.Homology k) := by
    intro k hk; rcases k with _ | _ | m
    · omega
    · have : Subsingleton (rationalIntervalInvolution.totalComplex.cycles 1) := by
        change Subsingleton (LinearMap.ker rationalIntervalDiff0); rw [hker]; infer_instance
      exact rationalIntervalInvolution.totalComplex.subsingleton_homology_of_cycles 1
    · exact rationalIntervalInvolution.totalComplex.subsingleton_homology_of_gt (by omega)
  have hb1 : rationalIntervalInvolution.totalComplex.bettiNumber 1 = 0 := by
    have := hpos 1 (le_refl 1); exact Module.finrank_zero_of_subsingleton
  have hval : rationalIntervalInvolution.totalComplex.eulerChar = 1 := by
    rw [BoundedChainComplex.eulerChar, Finset.sum_range_succ, Finset.sum_range_one]
    change (-1 : ℤ) ^ 0 * (Module.finrank ℚ (Fin 3 → ℚ) : ℤ) +
      (-1 : ℤ) ^ 1 * (Module.finrank ℚ (Fin 2 → ℚ) : ℤ) = 1; simp
  have hb0 : rationalIntervalInvolution.totalComplex.bettiNumber 0 = 1 := by
    have := betti0_sub_betti1_eq_eulerChar rationalIntervalInvolution.totalComplex; omega
  have hid : rationalIntervalInvolution.involutionEndo.inducedHomology 0 = LinearMap.id := by
    ext x; obtain ⟨z, rfl⟩ := rationalIntervalInvolution.totalComplex.homologyMk_surjective 0 x
    rw [LinearMap.id_apply, ← sub_eq_zero, ChainEndo.inducedHomology_mk _ 0 z trivial, ← map_sub,
      rationalIntervalInvolution.totalComplex.homologyMk_eq_zero_iff]
    let zf : Fin 3 → ℚ := z.1
    refine ⟨(![zf 0 - zf 2, zf 2 - zf 0] : Fin 2 → ℚ), ?_⟩
    funext (i : Fin 3); fin_cases i <;> [change -(zf 0 - zf 2) = zf 2 - zf 0;
      change (zf 0 - zf 2) + (zf 2 - zf 0) = zf 1 - zf 1;
      change -(zf 2 - zf 0) = zf 0 - zf 2] <;> ring
  exact ⟨lefschetzNumber_eq_one_of_rationalHomologyDisk _ hb0 hid hpos,
    rationalHomologyDisk_involution_fixedPoint_nonempty _ hb0 hid hpos⟩

/-- Classical Mazur cork relator word `a * b * a⁻¹ * b * a * b⁻¹` in `FreeGroup (Fin 2)`. -/
def mazurCorkWord : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
    FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹

/-- The classical Mazur cork word has exponent pair `(1, 1)`. -/
theorem mazurCorkWord_exponentPair : wordExponentPair mazurCorkWord = (1, 1) := by
  unfold mazurCorkWord; simp

/-- The symmetric Mazur cork presentation has trivial abelianization. -/
theorem mazurCorkGroup_perfect_abelianization :
    Subsingleton (Group.Abelianization (MazurGroup mazurCorkWord)) := by
  rw [mazurTwoGenerator_balancedPerfectAbelianization_iff_cases, mazurCorkWord_exponentPair]; simp

/-- Sharpness counterexample: `w = a * b²` has exponent pair `(1, 2)` and nontrivial
abelianization. -/
theorem mazurNonPerfect_counterexample :
    ¬ Subsingleton (Group.Abelianization (MazurGroup (FreeGroup.of 0 * FreeGroup.of 1 ^ 2))) := by
  rw [mazurTwoGenerator_balancedPerfectAbelianization_iff_cases]
  have hw : wordExponentPair (FreeGroup.of 0 * FreeGroup.of 1 ^ 2) = (1, 2) := by simp [sq]
  rw [hw]; decide

end NumericalAnalysis.KantorovichLensMazur
