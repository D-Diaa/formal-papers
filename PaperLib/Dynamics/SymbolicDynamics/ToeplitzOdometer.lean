module

public import PaperLib.Dynamics.Minimal.Equicontinuous.FactorAut
public import PaperLib.Dynamics.SymbolicDynamics.RegularToeplitz
public import PaperLib.Dynamics.SymbolicDynamics.Toeplitz

import Mathlib.Data.Nat.GCD.Basic

/-!
# Toeplitz Subshifts, Essential Period Structures, and Maximal Equicontinuous Odometer Factors

This module bridges bi-infinite Toeplitz sequences and subshifts
(`SymbolicDynamics.FullShift.IsToeplitzPoint`, `Subshift.IsToeplitz`) with inverse-limit odometers
(`PaperLib.Dynamics.InvLimOdometer`) and dynamical endomorphism/automorphism groups
(`Dynamics.DynEnd`, `Dynamics.DynAut`):

1. **Shift Homeomorphisms and Conjugacy Invariants (`SymbolicDynamics.FullShift.Subshift`,
   `Dynamics`)**:
   - `Subshift.restrictShiftHomeomorph`: the shift map $x \mapsto \sigma^g(x)$ on a subshift over
     an additive commutative group $G$, bundled as a homeomorphism $X \simeq_t X$.
   - `Dynamics.Homeomorph.dynEndMulEquiv` and `Dynamics.Homeomorph.dynAutMulEquiv`: topological
     conjugacies of dynamical systems induce monoid and group isomorphisms on dynamical
     endomorphisms and automorphisms.
2. **Skeleton Maps and Essential Period Structures (`Dynamics`)**:
   - `Dynamics.skeleton`: the $p$-periodic skeleton
     $S_p(x) \in (\mathcal{A} \cup \{?\})^{\mathbb{Z}}$ encoding $x_n$ for
     $n \in \mathrm{Per}_p(x)$ and $?$ (`none`) elsewhere.
   - `Dynamics.isEssentialPeriod_iff_forall_periodicPart_ne`: characterization of essential periods
     by strict inclusion of periodic parts for proper divisors.
   - `Dynamics.IsToeplitzPoint.exists_essentialPeriodStructure_one`: extraction of a dividing
     periodic structure $(p_k)_{k \in \mathbb{N}}$ of essential periods with $p_0 = 1$ covering
     $\mathbb{Z}$.
3. **Maximal Equicontinuous Odometer Factor of a Toeplitz Subshift (`Dynamics.toeplitzFactor`)**:
   - `Dynamics.toeplitzOdometerSeq` and `Dynamics.toeplitzFactor`: continuous surjective
     semiconjugacy $\pi : (X, \sigma) \to (\widetilde{\mathbb{Z}}(s), +\tilde{1})$ sending the
     generating Toeplitz point $x$ to $0$, recovering the shifted skeleton identity
     $S_{p_k}(y) = \sigma^{j_k} S_{p_k}(x)$, almost one-to-one property, maximal equicontinuous
     factor property, and commutativity of $\mathrm{End}(X, \sigma)$ and $\mathrm{Aut}(X, \sigma)$.

## Main declarations

- `SymbolicDynamics.FullShift.Subshift.restrictShiftHomeomorph`,
  `SymbolicDynamics.FullShift.Subshift.restrictShiftHomeomorph_zpow_apply`,
  `SymbolicDynamics.FullShift.Subshift.IsMinimalSubset.isMinimal_restrictShiftHomeomorph`,
  `SymbolicDynamics.FullShift.Subshift.IsToeplitz.isMinimal_restrictShiftHomeomorph`,
  `Dynamics.Homeomorph.dynEndMulEquiv`,
  `Dynamics.Homeomorph.dynAutMulEquiv`: shift homeomorphisms on subshifts
  and conjugacy invariance of endomorphism and automorphism groups.
- `Dynamics.skeleton`, `Dynamics.skeleton_shift`,
  `Dynamics.isEssentialPeriod_iff_forall_periodicPart_ne`,
  `Dynamics.exists_essentialPeriod_dvd_of_pos`,
  `Dynamics.IsToeplitzPoint.exists_essentialPeriodStructure_one`: skeleton maps and essential
  period structures.
- `Dynamics.toeplitzOdometerSeq`, `Dynamics.toeplitzFactor`,
  `Dynamics.continuous_toeplitzFactor`, `Dynamics.surjective_toeplitzFactor`,
  `Dynamics.semiconj_toeplitzFactor`, `Dynamics.toeplitzFactor_base`,
  `Dynamics.toeplitzFactor_fiber_zero`, `Dynamics.skeleton_eq_shift_of_mem_hull`,
  `Topology.IsAlmostOneToOne.of_isMinimal_singleton_fiber`,
  `Dynamics.isAlmostOneToOne_toeplitzFactor`,
  `Dynamics.isMaximalEquicontinuousFactor_toeplitzFactor`,
  `SymbolicDynamics.FullShift.Subshift.IsToeplitz.dynEnd_comm`,
  `SymbolicDynamics.FullShift.Subshift.IsToeplitz.dynAut_comm`: maximal equicontinuous odometer
  factor and commutativity of Toeplitz endomorphism and automorphism groups.
-/

public section

open Filter Function Set SymbolicDynamics.FullShift TopologicalSpace UniformSpace
open PaperLib.Dynamics (Odometer compactSpace_invLimOdometer_of_pos)
open scoped Topology

/-! ### Section 1: Shift Homeomorphisms on Subshifts -/

section SubshiftHomeo

namespace SymbolicDynamics.FullShift

section GroupShift

variable {α G : Type*} [TopologicalSpace α] [AddCommGroup G]

/-- The shift by `g : G` on a subshift `X : Subshift α G` bundled as a homeomorphism `X ≃ₜ X`. -/
@[expose]
def Subshift.restrictShiftHomeomorph (X : Subshift α G) (g : G) : X ≃ₜ X where
  toFun := X.restrictShift g
  invFun := X.restrictShift (-g)
  left_inv x := by
    apply Subtype.ext
    change shift (-g) (shift g x.1) = x.1
    rw [← shift_add, add_neg_cancel, shift_zero]
  right_inv x := by
    apply Subtype.ext
    change shift g (shift (-g) x.1) = x.1
    rw [← shift_add, neg_add_cancel, shift_zero]
  continuous_toFun := X.continuous_restrictShift g
  continuous_invFun := X.continuous_restrictShift (-g)

@[simp, grind =]
theorem Subshift.restrictShiftHomeomorph_apply (X : Subshift α G) (g : G) (x : X) :
    X.restrictShiftHomeomorph g x = X.restrictShift g x := rfl

@[simp, grind =]
theorem Subshift.restrictShiftHomeomorph_symm_apply (X : Subshift α G) (g : G) (x : X) :
    (X.restrictShiftHomeomorph g).symm x = X.restrictShift (-g) x := rfl

@[simp, grind =]
theorem Subshift.coe_restrictShiftHomeomorph_apply (X : Subshift α G) (g : G) (x : X) :
    ((X.restrictShiftHomeomorph g x : X) : G → α) = shift g x.1 := rfl

/-- Integer powers of `Subshift.restrictShiftHomeomorph X g` shift by `n • g`. -/
@[simp, grind =]
theorem Subshift.restrictShiftHomeomorph_zpow_apply (X : Subshift α G) (g : G) (n : ℤ) (x : X) :
    ((X.restrictShiftHomeomorph g) ^ n) x = X.restrictShift (n • g) x := by
  induction n using Int.induction_on with
  | zero =>
    apply Subtype.ext
    simp
  | succ m ih =>
    apply Subtype.ext
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply,
      restrictShiftHomeomorph_apply, ih]
    change shift g (shift ((m : ℤ) • g) x.1) = shift ((1 + (m : ℤ)) • g) x.1
    rw [← shift_add, add_zsmul, one_zsmul, add_comm ((m : ℤ) • g) g]
  | pred m ih =>
    apply Subtype.ext
    rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply,
      Homeomorph.inv_def, restrictShiftHomeomorph_symm_apply, ih]
    change shift (-g) (shift ((-(m : ℤ)) • g) x.1) = shift ((-1 + -(m : ℤ)) • g) x.1
    rw [← shift_add, add_zsmul, neg_one_zsmul, add_comm ((-(m : ℤ)) • g) (-g)]

end GroupShift

/-- Forward-orbit minimality `Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ` implies
two-sided homeomorphism minimality `(X.restrictShiftHomeomorph 1).IsMinimal`. -/
theorem Subshift.IsMinimalSubset.isMinimal_restrictShiftHomeomorph {α : Type*} [TopologicalSpace α]
    {X : Subshift α ℤ} (hmin : Dynamics.IsMinimalSubset (X.restrictShift (1 : ℤ)) Set.univ) :
    (X.restrictShiftHomeomorph (1 : ℤ)).IsMinimal := by
  rw [Homeomorph.isMinimal_iff_forall_dense_orbit]
  have hfwd := (Dynamics.isMinimalSubset_univ_iff (X.continuous_restrictShift 1)).mp hmin
  intro x
  refine (hfwd.2 x).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨(n : ℤ), ?_⟩
  dsimp only
  rw [Subshift.restrictShiftHomeomorph_zpow_apply]
  have h1 : ((n : ℤ) • (1 : ℤ)) = (n : ℤ) := by simp
  rw [h1, Subshift.restrictShift_iterate]

/-- Every Toeplitz subshift over a discrete alphabet is minimal under `restrictShiftHomeomorph 1`.
-/
theorem Subshift.IsToeplitz.isMinimal_restrictShiftHomeomorph {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {X : Subshift α ℤ} (hX : X.IsToeplitz) :
    (X.restrictShiftHomeomorph (1 : ℤ)).IsMinimal :=
  Subshift.IsMinimalSubset.isMinimal_restrictShiftHomeomorph hX.isMinimalSubset_restrictShift

end SymbolicDynamics.FullShift

namespace Dynamics

/-- A topological conjugacy `e : X ≃ₜ Y` satisfying `Function.Semiconj e T S` induces a monoid
isomorphism `DynEnd T ≃* DynEnd S`. -/
def Homeomorph.dynEndMulEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : X ≃ₜ X} {S : Y ≃ₜ Y} (e : X ≃ₜ Y) (he : Function.Semiconj e T S) :
    DynEnd T ≃* DynEnd S where
  toFun φ :=
    { toFun := fun y ↦ e (φ (e.symm y))
      continuous_toFun := e.continuous.comp (φ.continuous.comp e.symm.continuous)
      surjective_toFun := e.surjective.comp (φ.surjective.comp e.symm.surjective)
      comm_toFun := fun y ↦ by
        have h1 : e.symm (S y) = T (e.symm y) := by
          apply e.injective
          rw [e.apply_symm_apply, he (e.symm y), e.apply_symm_apply]
        change e (φ (e.symm (S y))) = S (e (φ (e.symm y)))
        rw [h1, φ.semiconj (e.symm y), he (φ (e.symm y))] }
  invFun ψ :=
    { toFun := fun x ↦ e.symm (ψ (e x))
      continuous_toFun := e.symm.continuous.comp (ψ.continuous.comp e.continuous)
      surjective_toFun := e.symm.surjective.comp (ψ.surjective.comp e.surjective)
      comm_toFun := fun x ↦ by
        have h1 : e.symm (S (ψ (e x))) = T (e.symm (ψ (e x))) := by
          apply e.injective
          rw [e.apply_symm_apply, he (e.symm (ψ (e x))), e.apply_symm_apply]
        change e.symm (ψ (e (T x))) = T (e.symm (ψ (e x)))
        rw [he x, ψ.semiconj (e x), h1] }
  left_inv φ := DynEnd.ext fun x ↦ by
    change e.symm (e (φ (e.symm (e x)))) = φ x
    simp
  right_inv ψ := DynEnd.ext fun y ↦ by
    change e (e.symm (ψ (e (e.symm y)))) = ψ y
    simp
  map_mul' φ₁ φ₂ := DynEnd.ext fun y ↦ by
    change e (φ₁ (φ₂ (e.symm y))) = e (φ₁ (e.symm (e (φ₂ (e.symm y)))))
    simp

/-- A topological conjugacy `e : X ≃ₜ Y` satisfying `Function.Semiconj e T S` induces a group
isomorphism `DynAut T ≃* DynAut S`. -/
def Homeomorph.dynAutMulEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : X ≃ₜ X} {S : Y ≃ₜ Y} (e : X ≃ₜ Y) (he : Function.Semiconj e T S) :
    DynAut T ≃* DynAut S where
  toFun φ :=
    { toHomeomorph := (e.symm.trans φ.toHomeomorph).trans e
      comm_toHomeomorph := fun y ↦ (Homeomorph.dynEndMulEquiv e he φ.toDynEnd).semiconj y }
  invFun ψ :=
    { toHomeomorph := (e.trans ψ.toHomeomorph).trans e.symm
      comm_toHomeomorph := fun x ↦ ((Homeomorph.dynEndMulEquiv e he).symm ψ.toDynEnd).semiconj x }
  left_inv φ := DynAut.ext fun x ↦ by
    change e.symm (e (φ (e.symm (e x)))) = φ x
    simp
  right_inv ψ := DynAut.ext fun y ↦ by
    change e (e.symm (ψ (e (e.symm y)))) = ψ y
    simp
  map_mul' φ₁ φ₂ := DynAut.ext fun y ↦ by
    change e (φ₁ (φ₂ (e.symm y))) = e (φ₁ (e.symm (e (φ₂ (e.symm y)))))
    simp

end Dynamics

end SubshiftHomeo

/-! ### Section 2: Skeleton Maps and Essential Period Structures -/

section EssentialPeriodStructures

namespace Dynamics

section SkeletonAndEssential

variable {A : Type*}

/-- The $p$-periodic skeleton $S_p(x) \in (\mathcal{A} \cup \{?\})^{\mathbb{Z}}$ of a bi-infinite
sequence $x : \mathbb{Z} \to A$, equal to `some (x n)` for $n \in \mathrm{Per}_p(x)$ and `none`
(`?`) otherwise. -/
noncomputable def skeleton (x : ℤ → A) (p : ℕ) : ℤ → Option A := by
  classical
  exact fun n ↦ if n ∈ periodicPart x p then some (x n) else none

/-- Definitional expansion of `Dynamics.skeleton`. -/
theorem skeleton_def (x : ℤ → A) (p : ℕ) :
    skeleton x p =
      by classical exact fun n ↦ if n ∈ periodicPart x p then some (x n) else none := by
  classical
  funext n
  by_cases hn : n ∈ periodicPart x p <;> simp [skeleton, hn]

/-- Evaluation of `Dynamics.skeleton x p` at `n : ℤ`. -/
theorem skeleton_apply_of_mem {x : ℤ → A} {p : ℕ} {n : ℤ} (hn : n ∈ periodicPart x p) :
    skeleton x p n = some (x n) := by
  classical
  simp [skeleton, hn]

/-- Evaluation of `Dynamics.skeleton x p` outside `periodicPart x p`. -/
theorem skeleton_apply_of_notMem {x : ℤ → A} {p : ℕ} {n : ℤ} (hn : n ∉ periodicPart x p) :
    skeleton x p n = none := by
  classical
  simp [skeleton, hn]

/-- Shifting a sequence commutes with taking its $p$-periodic skeleton:
$S_p(\sigma^k x) = \sigma^k S_p(x)$. -/
theorem skeleton_shift (x : ℤ → A) (p : ℕ) (k : ℤ) :
    skeleton (shift k x) p = shift k (skeleton x p) := by
  classical
  funext n
  have hmem : n ∈ periodicPart (shift k x) p ↔ k + n ∈ periodicPart x p := by
    simp only [mem_periodicPart_iff, shift_apply]
    refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
    · simpa [add_assoc] using h m
    · simpa [add_assoc] using h m
  by_cases hn : k + n ∈ periodicPart x p
  · rw [skeleton_apply_of_mem (hmem.mpr hn)]
    dsimp only [shift]
    rw [skeleton_apply_of_mem hn]
  · rw [skeleton_apply_of_notMem (fun h ↦ hn (hmem.mp h))]
    dsimp only [shift]
    rw [skeleton_apply_of_notMem hn]

/-- Characterization of essential periods: $p$ is an essential period of $x$ if and only if
$p > 0$ and $\mathrm{Per}_q(x) \ne \mathrm{Per}_p(x)$ for every $1 \le q < p$. -/
theorem isEssentialPeriod_iff_forall_periodicPart_ne (x : ℤ → A) (p : ℕ) :
    IsEssentialPeriod x p ↔
      0 < p ∧ ∀ q : ℕ, 0 < q → q < p → periodicPart x q ≠ periodicPart x p := by
  rw [isEssentialPeriod_iff]
  refine and_congr_right fun hp ↦ ⟨fun hess q hq0 hqp heq ↦ ?_, fun hne r hndvd ↦ ?_⟩
  · have hndvd : ¬ ((p : ℤ) ∣ (q : ℤ)) := by
      rw [Int.ofNat_dvd]
      exact Nat.not_dvd_of_pos_of_lt hq0 hqp
    obtain ⟨n, hnp, hneq⟩ := hess (q : ℤ) hndvd
    have hnq : n ∈ periodicPart x q := heq ▸ hnp
    have h1 := hnq 1
    rw [one_mul] at h1
    exact hneq h1
  · set q : ℕ := Nat.gcd p r.natAbs
    have hq0 : 0 < q := Nat.gcd_pos_of_pos_left r.natAbs hp
    have hq_le : q ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p r.natAbs)
    have hqp : q < p := by
      refine lt_of_le_of_ne hq_le fun hqp_eq ↦ hndvd ?_
      have hdvd_abs : p ∣ r.natAbs := hqp_eq ▸ Nat.gcd_dvd_right p r.natAbs
      exact Int.ofNat_dvd_left.mpr hdvd_abs
    have hsub : periodicPart x q ⊆ periodicPart x p :=
      periodicPart_mono_dvd (Nat.gcd_dvd_left p r.natAbs)
    have hssub : periodicPart x q ⊂ periodicPart x p :=
      ssubset_of_subset_of_ne hsub (hne q hq0 hqp)
    obtain ⟨n, hnp, hnq⟩ := Set.exists_of_ssubset hssub
    by_contra! hall
    apply hnq
    have hnat : ∀ (a : ℕ) (m : ℤ), m ∈ periodicPart x p →
        m + (a : ℤ) * r ∈ periodicPart x p ∧ x (m + (a : ℤ) * r) = x m := by
      intro a
      induction a with
      | zero => intro m hm; simpa using hm
      | succ a ih =>
        intro m hm
        obtain ⟨ham, hxam⟩ := ih m hm
        have hstep_per : (m + (a : ℤ) * r) + r ∈ periodicPart x p := by
          intro t
          have ht1 : ((m + (a : ℤ) * r) + r) + t * (p : ℤ) =
              ((m + (a : ℤ) * r) + t * (p : ℤ)) + r := by ring
          rw [ht1, hall _ ((periodicPart_add_mul_iff (m + (a : ℤ) * r) t).mpr ham), ham t,
            hall _ ham]
        have hstep_val : x ((m + (a : ℤ) * r) + r) = x m :=
          (hall _ ham).trans hxam
        simpa [Nat.cast_succ, add_mul, one_mul, add_assoc] using And.intro hstep_per hstep_val
    have hint : ∀ (c : ℤ) (m : ℤ), m ∈ periodicPart x p →
        m + c * r ∈ periodicPart x p ∧ x (m + c * r) = x m := by
      intro c m hm
      have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
      set a : ℕ := (c % (p : ℤ)).toNat
      set b : ℤ := c / (p : ℤ)
      have ha_eq : (a : ℤ) = c % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg c hpz.ne')
      have hc_eq : c = (a : ℤ) + b * (p : ℤ) := by
        have hdiv := Int.emod_add_mul_ediv c (p : ℤ)
        rw [ha_eq]; linarith
      obtain ⟨ham, hxam⟩ := hnat a m hm
      have harg : m + c * r = (m + (a : ℤ) * r) + (b * r) * (p : ℤ) := by
        rw [hc_eq]; ring
      rw [harg]
      exact ⟨(periodicPart_add_mul_iff (m + (a : ℤ) * r) (b * r)).mpr ham,
        (ham (b * r)).trans hxam⟩
    intro k
    have hd_eq : (q : ℤ) = (p : ℤ) * Nat.gcdA p r.natAbs + (r.natAbs : ℤ) * Nat.gcdB p r.natAbs :=
      Nat.gcd_eq_gcd_ab p r.natAbs
    rcases Int.natAbs_eq r with hr_pos | hr_neg
    · have hsplit : n + k * (q : ℤ) =
          (n + (k * Nat.gcdB p r.natAbs) * r) + (k * Nat.gcdA p r.natAbs) * (p : ℤ) := by
        rw [hd_eq]
        linear_combination (k * Nat.gcdB p r.natAbs) * hr_pos.symm
      obtain ⟨hper1, hval1⟩ := hint (k * Nat.gcdB p r.natAbs) n hnp
      rw [hsplit, hper1 (k * Nat.gcdA p r.natAbs), hval1]
    · have hsplit : n + k * (q : ℤ) =
          (n + (-k * Nat.gcdB p r.natAbs) * r) + (k * Nat.gcdA p r.natAbs) * (p : ℤ) := by
        rw [hd_eq]
        linear_combination (-k * Nat.gcdB p r.natAbs) * hr_neg.symm
      obtain ⟨hper1, hval1⟩ := hint (-k * Nat.gcdB p r.natAbs) n hnp
      rw [hsplit, hper1 (k * Nat.gcdA p r.natAbs), hval1]

/-- For every positive period $P > 0$, there exists a unique minimal essential period $q \mid P$
with $\mathrm{Per}_q(x) = \mathrm{Per}_P(x)$. -/
theorem exists_essentialPeriod_dvd_of_pos (x : ℤ → A) {P : ℕ} (hP : 0 < P) :
    ∃ q : ℕ, q ∣ P ∧ periodicPart x q = periodicPart x P ∧ IsEssentialPeriod x q := by
  classical
  have hex : ∃ q : ℕ, 0 < q ∧ periodicPart x q = periodicPart x P := ⟨P, hP, rfl⟩
  let q : ℕ := Nat.find hex
  have hq_spec : 0 < q ∧ periodicPart x q = periodicPart x P := Nat.find_spec hex
  have hq_min : ∀ q' : ℕ, q' < q → ¬ (0 < q' ∧ periodicPart x q' = periodicPart x P) :=
    fun q' hlt ↦ Nat.find_min hex hlt
  have hess : IsEssentialPeriod x q := by
    rw [isEssentialPeriod_iff_forall_periodicPart_ne]
    refine ⟨hq_spec.1, fun q' hq'0 hq'q heq ↦ hq_min q' hq'q ⟨hq'0, heq.trans hq_spec.2⟩⟩
  have hq_dvd : q ∣ P := by
    by_contra hndvd
    have hndvdZ : ¬ ((q : ℤ) ∣ (P : ℤ)) := fun h ↦ hndvd (Int.ofNat_dvd.mp h)
    obtain ⟨n, hn, hneq⟩ := hess.2 (P : ℤ) hndvdZ
    have hnP : n ∈ periodicPart x P := hq_spec.2 ▸ hn
    have h1 := hnP 1
    rw [one_mul] at h1
    exact hneq h1
  exact ⟨q, hq_dvd, hq_spec.2, hess⟩

/-- Every bi-infinite Toeplitz sequence $x : \mathbb{Z} \to A$ admits a periodic structure
$(p_k)_{k \in \mathbb{N}}$ of essential periods with $p_0 = 1$ and
$\bigcup_{k \in \mathbb{N}} \mathrm{Per}_{p_k}(x) = \mathbb{Z}$. -/
theorem IsToeplitzPoint.exists_essentialPeriodStructure_one {x : ℤ → A} (hx : IsToeplitzPoint x) :
    ∃ p : ℕ → ℕ, p 0 = 1 ∧ IsPeriodStructure p ∧
      (∀ k : ℕ, IsEssentialPeriod x (p k)) ∧
      (⋃ k : ℕ, periodicPart x (p k)) = Set.univ := by
  classical
  let enumZ : ℕ → ℤ := Equiv.intEquivNat.symm
  have henumZ : Function.Surjective enumZ := Equiv.intEquivNat.symm.surjective
  let m : ℕ → ℕ := fun k ↦ (hx (enumZ k)).choose
  have hm_pos : ∀ k : ℕ, 0 < m k := fun k ↦ (hx (enumZ k)).choose_spec.1
  have hm_mem : ∀ k : ℕ, enumZ k ∈ periodicPart x (m k) := fun k c ↦
    (hx (enumZ k)).choose_spec.2 c
  let P : ℕ → ℕ := Nat.rec 1 (fun k acc ↦ acc * m k)
  have hP_zero : P 0 = 1 := rfl
  have hP_pos : ∀ k : ℕ, 0 < P k := by
    intro k
    induction k with
    | zero => exact Nat.one_pos
    | succ k ih => exact Nat.mul_pos ih (hm_pos k)
  have hP_dvd : ∀ k : ℕ, P k ∣ P (k + 1) := fun k ↦ ⟨m k, rfl⟩
  let p : ℕ → ℕ := fun k ↦ (exists_essentialPeriod_dvd_of_pos x (hP_pos k)).choose
  have hp_spec : ∀ k : ℕ, p k ∣ P k ∧ periodicPart x (p k) = periodicPart x (P k) ∧
      IsEssentialPeriod x (p k) :=
    fun k ↦ (exists_essentialPeriod_dvd_of_pos x (hP_pos k)).choose_spec
  have hp_zero : p 0 = 1 := by
    have h1 := (hp_spec 0).1
    rw [hP_zero] at h1
    exact Nat.dvd_one.mp h1
  have hp_dvd : ∀ k : ℕ, p k ∣ p (k + 1) := by
    intro k
    by_contra hndvd
    have hndvdZ : ¬ ((p k : ℤ) ∣ (p (k + 1) : ℤ)) := fun h ↦ hndvd (Int.ofNat_dvd.mp h)
    obtain ⟨n, hn, hneq⟩ := (hp_spec k).2.2.2 (p (k + 1) : ℤ) hndvdZ
    have hn' : n ∈ periodicPart x (p (k + 1)) := by
      rw [(hp_spec (k + 1)).2.1]
      apply periodicPart_mono_dvd (hP_dvd k)
      rwa [← (hp_spec k).2.1]
    have h1 := hn' 1
    rw [one_mul] at h1
    exact hneq h1
  have hunion : (⋃ k : ℕ, periodicPart x (p k)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro n
    obtain ⟨k, rfl⟩ := henumZ n
    refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
    rw [(hp_spec (k + 1)).2.1]
    exact periodicPart_mono_dvd ⟨P k, by dsimp [P]; ring⟩ (hm_mem k)
  exact ⟨p, hp_zero, ⟨fun k ↦ (hp_spec k).2.2.1, hp_dvd⟩, fun k ↦ (hp_spec k).2.2, hunion⟩

end SkeletonAndEssential

end Dynamics

end EssentialPeriodStructures

/-! ### Section 3: Maximal Equicontinuous Odometer Factor of a Toeplitz Subshift -/

section ToeplitzOdometerFactor

namespace Dynamics

/-- Given a period structure $(p_k)_{k \in \mathbb{N}}$, the associated odometer base sequence
$s_0 = p_0$ and $s_{k+1} = p_{k+1}/p_k$. -/
@[expose]
def toeplitzOdometerSeq (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => p 0
  | k + 1 => p (k + 1) / p k

@[simp, grind =]
theorem toeplitzOdometerSeq_zero (p : ℕ → ℕ) : toeplitzOdometerSeq p 0 = p 0 := rfl

@[simp, grind =]
theorem toeplitzOdometerSeq_succ (p : ℕ → ℕ) (k : ℕ) :
    toeplitzOdometerSeq p (k + 1) = p (k + 1) / p k := rfl

/-- For a period structure `p`, every entry of `toeplitzOdometerSeq p` is strictly positive. -/
theorem toeplitzOdometerSeq_pos {p : ℕ → ℕ} (hp : IsPeriodStructure p) (k : ℕ) :
    0 < toeplitzOdometerSeq p k := by
  cases k with
  | zero => exact hp.pos 0
  | succ k =>
    rw [toeplitzOdometerSeq_succ]
    exact Nat.div_pos (Nat.le_of_dvd (hp.pos (k + 1)) (hp.dvd_succ k)) (hp.pos k)

/-- For a period structure `p`, the `(k + 1)`-st partial product of `toeplitzOdometerSeq p`
equals `p k`. -/
theorem partialProd_toeplitzOdometerSeq_succ {p : ℕ → ℕ} (hp : IsPeriodStructure p) (k : ℕ) :
    Odometer.partialProd (toeplitzOdometerSeq p) (k + 1) = p k := by
  induction k with
  | zero => simp [toeplitzOdometerSeq]
  | succ k ih =>
    rw [Odometer.partialProd_succ, ih, toeplitzOdometerSeq_succ]
    exact Nat.mul_div_cancel' (hp.dvd_succ k)

section FactorConstruction

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]

omit [DiscreteTopology A] [Finite A] in
private lemma dense_orbit_hull_singleton (x : ℤ → A) :
    let X : Subshift A ℤ := Subshift.hull ({x} : Set (ℤ → A))
    DenseRange (fun k : ℤ ↦
      (⟨shift k x, X.mapsTo k (Subshift.subset_hull _ rfl)⟩ : X)) := by
  intro X
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro y
  have hmem : y.1 ∈ closure (Set.range fun k : ℤ ↦ shift k x) := by
    let Y : Subshift A ℤ :=
      ⟨closure (Set.range fun k : ℤ ↦ shift k x), isClosed_closure, fun g z hz ↦ by
        have hcont : Continuous (shift g : (ℤ → A) → ℤ → A) := continuous_shift g
        have h1 := image_closure_subset_closure_image hcont ⟨z, hz, rfl⟩
        refine closure_mono ?_ h1
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k + g, by dsimp only; rw [shift_add]⟩⟩
    have hsub : Subshift.hull ({x} : Set (ℤ → A)) ≤ Y := by
      rw [Subshift.hull_le_iff]
      rintro y hy
      rw [mem_singleton_iff.mp hy]
      exact subset_closure ⟨0, shift_zero x⟩
    exact hsub y.2
  rw [mem_closure_iff] at hmem ⊢
  intro U hU hyU
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  rcases hmem V hV hyU with ⟨_, hVmem, k, rfl⟩
  exact ⟨⟨shift k x, X.mapsTo k (Subshift.subset_hull _ rfl)⟩, hVmem, k, rfl⟩

private lemma zmod_intCast_eq_iff_dvd' {p : ℕ} (hp : 0 < p) (k : ℤ) (r : ZMod p) :
    (k : ZMod p) = r ↔ (p : ℤ) ∣ k - (r.val : ℤ) := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [← sub_eq_zero]
  conv_lhs => rw [← ZMod.natCast_zmod_val r, ← Int.cast_natCast, ← Int.cast_sub]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

omit [TopologicalSpace A] [DiscreteTopology A] [Finite A] in
private lemma eq_of_mem_periodicPart_of_mod_eq' {x : ℤ → A} {p : ℕ}
    {m n : ℤ} (hm : m ∈ periodicPart x p) (hdvd : (p : ℤ) ∣ n - m) :
    x n = x m := by
  rcases hdvd with ⟨k, hk⟩
  have hn : n = m + k * (p : ℤ) := by linarith
  rw [hn]
  exact hm k

/-- Bundled odometer factor data on `X = Subshift.hull {x}` for an essential period structure. -/
private structure ToeplitzFactorBundle (x : ℤ → A) (p : ℕ → ℕ) where
  proj : Subshift.hull ({x} : Set (ℤ → A)) →
    PaperLib.Dynamics.InvLimOdometer (toeplitzOdometerSeq p)
  continuous_proj : Continuous proj
  surjective_proj : Function.Surjective proj
  semiconj_proj : Function.Semiconj proj
    ((Subshift.hull ({x} : Set (ℤ → A))).restrictShiftHomeomorph 1)
    (InvLimOdometer.addOneHomeomorph (toeplitzOdometerSeq p))
  proj_base : proj ⟨x, Subshift.subset_hull _ rfl⟩ = 0
  fiber_zero : proj ⁻¹' {0} = {⟨x, Subshift.subset_hull _ rfl⟩}
  coord_succ_val_lt : ∀ (y : Subshift.hull ({x} : Set (ℤ → A))) (k : ℕ),
    ((proj y).1 (k + 1)).val < p k
  skeleton_eq : ∀ (y : Subshift.hull ({x} : Set (ℤ → A))) (k : ℕ),
    skeleton y.1 (p k) = shift (((proj y).1 (k + 1)).val : ℤ) (skeleton x (p k))

private noncomputable def buildToeplitzFactorBundle {x : ℤ → A} {p : ℕ → ℕ}
    (hp : IsPeriodStructure p) (hess : ∀ m : ℕ, IsEssentialPeriod x (p m))
    (hunion : (⋃ m : ℕ, periodicPart x (p m)) = Set.univ) :
    ToeplitzFactorBundle x p := by
  classical
  let X : Subshift A ℤ := Subshift.hull ({x} : Set (ℤ → A))
  let s : ℕ → ℕ := toeplitzOdometerSeq p
  have hs_pos : ∀ k : ℕ, 0 < s k := toeplitzOdometerSeq_pos hp
  let orb : ℤ → X := fun k ↦ ⟨shift k x, X.mapsTo k (Subshift.subset_hull _ rfl)⟩
  have horb_dense : DenseRange orb := dense_orbit_hull_singleton x
  let S : (m : ℕ) → ZMod (p m) → Set X := fun m r ↦
    {y : X | ∃ k : ℤ, (k : ZMod (p m)) = r ∧ y = orb k}
  let Cl : (m : ℕ) → ZMod (p m) → Set X := fun m r ↦ closure (S m r)
  have hCl_per : ∀ (m : ℕ) (r : ZMod (p m)) (y : X), y ∈ Cl m r →
      ∀ n ∈ periodicPart x (p m), y.1 (n - (r.val : ℤ)) = x n := by
    intro m r y hy n hn
    have hclosed : IsClosed {z : X | z.1 (n - (r.val : ℤ)) = x n} :=
      isClosed_eq ((continuous_apply (n - (r.val : ℤ))).comp continuous_subtype_val)
        continuous_const
    have hsub : S m r ⊆ {z : X | z.1 (n - (r.val : ℤ)) = x n} := by
      rintro z ⟨k, hk, rfl⟩
      change x (k + (n - (r.val : ℤ))) = x n
      have hdvd : (p m : ℤ) ∣ k - (r.val : ℤ) :=
        (zmod_intCast_eq_iff_dvd' (hp.pos m) k r).mp hk
      refine eq_of_mem_periodicPart_of_mod_eq' hn ?_
      rcases hdvd with ⟨c, hc⟩
      exact ⟨c, by linarith⟩
    exact (closure_minimal hsub hclosed) hy
  have hCl_disj : ∀ (m : ℕ) {r₁ r₂ : ZMod (p m)}, r₁ ≠ r₂ → Disjoint (Cl m r₁) (Cl m r₂) := by
    intro m r₁ r₂ hne
    have : NeZero (p m) := ⟨(hp.pos m).ne'⟩
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hndvd : ¬ ((p m : ℤ) ∣ (r₂.val : ℤ) - (r₁.val : ℤ)) := by
      intro hdvd
      have h0 : (((r₂.val : ℤ) - (r₁.val : ℤ) : ℤ) : ZMod (p m)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, sub_eq_zero] at h0
      exact hne h0.symm
    obtain ⟨n, hn_per, hn_ne⟩ := (hess m).2 ((r₂.val : ℤ) - (r₁.val : ℤ)) hndvd
    have hmem_u : n + ((r₂.val : ℤ) - (r₁.val : ℤ)) ∈ ⋃ M : ℕ, periodicPart x (p M) :=
      hunion.symm ▸ mem_univ _
    rcases mem_iUnion.mp hmem_u with ⟨M₁, hM₁⟩
    set M : ℕ := max m M₁
    have hdiv_mM : p m ∣ p M := hp.dvd_of_le (le_max_left m M₁)
    have hper_M : n + ((r₂.val : ℤ) - (r₁.val : ℤ)) ∈ periodicPart x (p M) :=
      periodicPart_mono_dvd (hp.dvd_of_le (le_max_right m M₁)) hM₁
    rcases hdiv_mM with ⟨d, hd⟩
    have hd_pos : 0 < d := by have := hp.pos M; nlinarith
    have hdz_pos : (0 : ℤ) < d := Nat.cast_pos.mpr hd_pos
    let F : Finset ℤ := (Finset.range d).image fun c : ℕ ↦
      n - (c : ℤ) * (p m : ℤ) - (r₁.val : ℤ)
    let U : Set X := {z : X | ∀ t ∈ F, z.1 t = y.1 t}
    have hU_open : IsOpen U := by
      have hEq : U = ⋂ t ∈ (F : Set ℤ),
          ((fun z : X ↦ z.1 t) ⁻¹' {y.1 t}) := by ext z; simp [U]
      rw [hEq]
      exact F.finite_toSet.isOpen_biInter fun t _ ↦
        (isOpen_discrete {y.1 t}).preimage ((continuous_apply t).comp continuous_subtype_val)
    have hyU : y ∈ U := fun _ _ ↦ rfl
    rcases mem_closure_iff.mp hy₂ U hU_open hyU with ⟨z, hzU, k, hk, rfl⟩
    have hdvd_k : (p m : ℤ) ∣ k - (r₂.val : ℤ) :=
      (zmod_intCast_eq_iff_dvd' (hp.pos m) k r₂).mp hk
    rcases hdvd_k with ⟨q, hq⟩
    set c : ℕ := (q % (d : ℤ)).toNat
    set j : ℤ := q / (d : ℤ)
    have hc_lt : c < d := by
      have h1 := Int.emod_lt_of_pos q hdz_pos
      have h2 := Int.emod_nonneg q hdz_pos.ne'
      dsimp [c]; omega
    have hq_eq : q = j * (d : ℤ) + (c : ℤ) := by
      have h1 := Int.emod_add_mul_ediv q (d : ℤ)
      have h2 : (c : ℤ) = q % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg q hdz_pos.ne')
      dsimp [j]; linarith
    set n' : ℤ := n - (c : ℤ) * (p m : ℤ)
    have hn'_per : n' ∈ periodicPart x (p m) := by
      rw [show n' = n + (-(c : ℤ)) * (p m : ℤ) by dsimp [n']; ring]
      exact (periodicPart_add_mul_iff n (-(c : ℤ))).mpr hn_per
    have hxn' : x n' = x n := by
      rw [show n' = n + (-(c : ℤ)) * (p m : ℤ) by dsimp [n']; ring]
      exact hn_per (-(c : ℤ))
    have ht_mem : n' - (r₁.val : ℤ) ∈ F :=
      Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc_lt, rfl⟩
    have h1 : y.1 (n' - (r₁.val : ℤ)) = x n :=
      (hCl_per m r₁ y hy₁ n' hn'_per).trans hxn'
    have h2 : (orb k).1 (n' - (r₁.val : ℤ)) = x (n + ((r₂.val : ℤ) - (r₁.val : ℤ))) := by
      change x (k + (n' - (r₁.val : ℤ))) = x (n + ((r₂.val : ℤ) - (r₁.val : ℤ)))
      have hk_eq : k = (r₂.val : ℤ) + q * (p m : ℤ) := by linarith
      have hpM_eq : (p M : ℤ) = (p m : ℤ) * (d : ℤ) := by exact_mod_cast hd
      have harg : k + (n' - (r₁.val : ℤ)) =
          (n + ((r₂.val : ℤ) - (r₁.val : ℤ))) + j * (p M : ℤ) := by
        rw [hk_eq, hq_eq, hpM_eq]; dsimp [n']; ring
      rw [harg]
      exact hper_M j
    exact hn_ne (h2.symm.trans ((hzU (n' - (r₁.val : ℤ)) ht_mem).trans h1))
  have hCl_cover : ∀ (m : ℕ) (y : X), ∃ r : ZMod (p m), y ∈ Cl m r := by
    intro m y
    have : NeZero (p m) := ⟨(hp.pos m).ne'⟩
    have hun : (⋃ r : ZMod (p m), Cl m r) = Set.univ := by
      rw [← closure_iUnion_of_finite]
      have hsub : Set.range orb ⊆ ⋃ r : ZMod (p m), S m r := by
        rintro _ ⟨k, rfl⟩
        exact mem_iUnion.mpr ⟨(k : ZMod (p m)), k, rfl, rfl⟩
      exact eq_univ_of_subset (closure_mono hsub) horb_dense.closure_eq
    exact mem_iUnion.mp (hun.symm ▸ mem_univ y)
  let φ : (m : ℕ) → X → ZMod (p m) := fun m y ↦ (hCl_cover m y).choose
  have hφ_mem : ∀ (m : ℕ) (y : X), y ∈ Cl m (φ m y) := fun m y ↦ (hCl_cover m y).choose_spec
  have hφ_eq_of_mem : ∀ {m : ℕ} {y : X} {r : ZMod (p m)}, y ∈ Cl m r → φ m y = r := by
    intro m y r hr
    by_contra hne
    exact Set.disjoint_left.mp (hCl_disj m hne) (hφ_mem m y) hr
  have hφ_orb : ∀ (m : ℕ) (k : ℤ), φ m (orb k) = (k : ZMod (p m)) := fun m k ↦
    hφ_eq_of_mem (subset_closure ⟨k, rfl, rfl⟩)
  have hφ_cont : ∀ m : ℕ, Continuous (φ m) := by
    intro m
    have : NeZero (p m) := ⟨(hp.pos m).ne'⟩
    rw [continuous_discrete_rng]
    intro r
    have hpre : φ m ⁻¹' {r} = Cl m r := by
      ext y
      exact ⟨fun h ↦ h ▸ hφ_mem m y, fun hy ↦ hφ_eq_of_mem hy⟩
    rw [hpre]
    have hcompl : (Cl m r)ᶜ = ⋃ (r' : ZMod (p m)) (_ : r' ≠ r), Cl m r' := by
      ext y
      simp only [mem_compl_iff, mem_iUnion]
      constructor
      · intro hy
        refine ⟨φ m y, fun hEq ↦ hy (hEq ▸ hφ_mem m y), hφ_mem m y⟩
      · rintro ⟨r', hne, hy'⟩ hy
        exact Set.disjoint_left.mp (hCl_disj m hne) hy' hy
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun r' ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
  have hφ_cast : ∀ {m₁ m₂ : ℕ} (hdvd : p m₁ ∣ p m₂) (y : X),
      ZMod.castHom hdvd (ZMod (p m₁)) (φ m₂ y) = φ m₁ y := by
    intro m₁ m₂ hdvd y
    have : NeZero (p m₁) := ⟨(hp.pos m₁).ne'⟩
    have : NeZero (p m₂) := ⟨(hp.pos m₂).ne'⟩
    have hEq : (fun z : X ↦ ZMod.castHom hdvd (ZMod (p m₁)) (φ m₂ z)) = φ m₁ := by
      refine horb_dense.equalizer (continuous_of_discreteTopology.comp (hφ_cont m₂))
        (hφ_cont m₁) (funext fun k ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hφ_orb m₂ k, hφ_orb m₁ k, map_intCast]
    exact congrFun hEq y
  let coord : (k : ℕ) → X → ZMod (Odometer.partialProd s k)
    | 0, _ => 0
    | k + 1, y => ZMod.cast (φ k y)
  have hcoord_succ_cast : ∀ (k : ℕ) (y : X),
      (coord (k + 1) y).cast = φ k y := by
    intro k y
    have : NeZero (p k) := ⟨(hp.pos k).ne'⟩
    have : NeZero (Odometer.partialProd s (k + 1)) :=
      ⟨(Odometer.partialProd_pos hs_pos (k + 1)).ne'⟩
    have heq : Odometer.partialProd s (k + 1) = p k := partialProd_toeplitzOdometerSeq_succ hp k
    dsimp [coord]
    apply ZMod.val_injective
    have hlt1 : (φ k y).val < Odometer.partialProd s (k + 1) := by
      have := ZMod.val_lt (φ k y)
      omega
    have hlt2 : ((φ k y).cast : ZMod (Odometer.partialProd s (k + 1))).val < p k := by
      have := ZMod.val_lt ((φ k y).cast : ZMod (Odometer.partialProd s (k + 1)))
      omega
    rw [ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2,
      ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
  have hcoord_cont : ∀ k : ℕ, Continuous (coord k) := by
    intro k
    cases k with
    | zero => exact continuous_const
    | succ k => exact continuous_of_discreteTopology.comp (hφ_cont k)
  have hcoord_orb : ∀ (k : ℕ) (n : ℤ), coord k (orb n) = (n : ZMod (Odometer.partialProd s k)) := by
    intro k n
    cases k with
    | zero =>
      have : NeZero (Odometer.partialProd s 0) := ⟨Nat.one_ne_zero⟩
      apply ZMod.val_injective
      have hlt := ZMod.val_lt (n : ZMod (Odometer.partialProd s 0))
      have h0 : Odometer.partialProd s 0 = 1 := rfl
      change 0 = (n : ZMod (Odometer.partialProd s 0)).val
      omega
    | succ k =>
      dsimp [coord]
      have hdvd : Odometer.partialProd s (k + 1) ∣ p k :=
        ⟨1, (partialProd_toeplitzOdometerSeq_succ hp k).symm.trans (mul_one _).symm⟩
      rw [hφ_orb k n, ZMod.cast_intCast hdvd]
  have hcompat : ∀ (y : X) (k : ℕ),
      ZMod.castHom (Odometer.partialProd_dvd_succ s k)
        (ZMod (Odometer.partialProd s k)) (coord (k + 1) y) = coord k y := by
    intro y k
    have : NeZero (Odometer.partialProd s k) := ⟨(Odometer.partialProd_pos hs_pos k).ne'⟩
    have hEq : (fun z : X ↦ ZMod.castHom (Odometer.partialProd_dvd_succ s k)
        (ZMod (Odometer.partialProd s k)) (coord (k + 1) z)) = coord k := by
      refine horb_dense.equalizer (continuous_of_discreteTopology.comp (hcoord_cont (k + 1)))
        (hcoord_cont k) (funext fun n ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hcoord_orb (k + 1) n, hcoord_orb k n, map_intCast]
    exact congrFun hEq y
  let proj : X → PaperLib.Dynamics.InvLimOdometer s :=
    fun y ↦ ⟨fun k ↦ coord k y, fun k ↦ hcompat y k⟩
  have hproj_cont : Continuous proj :=
    (continuous_pi hcoord_cont).subtype_mk fun y k ↦ hcompat y k
  have hproj_orb : ∀ (n : ℤ) (k : ℕ), (proj (orb n)).1 k = (n : ZMod (Odometer.partialProd s k)) :=
    fun n k ↦ hcoord_orb k n
  have hproj_semi : Function.Semiconj proj (X.restrictShiftHomeomorph 1)
      (InvLimOdometer.addOneHomeomorph s) := by
    have hEq : proj ∘ X.restrictShiftHomeomorph 1 = InvLimOdometer.addOneHomeomorph s ∘ proj := by
      refine horb_dense.equalizer (hproj_cont.comp (X.restrictShiftHomeomorph 1).continuous)
        ((InvLimOdometer.addOneHomeomorph s).continuous.comp hproj_cont) (funext fun n ↦ ?_)
      apply Subtype.ext
      funext k
      have hshift : X.restrictShiftHomeomorph 1 (orb n) = orb (n + 1) := by
        apply Subtype.ext
        change shift 1 (shift n x) = shift (n + 1) x
        rw [← shift_add, add_comm]
      change (proj (X.restrictShiftHomeomorph 1 (orb n))).1 k =
        (PaperLib.Dynamics.InvLimOdometer.addOne s (proj (orb n))).1 k
      rw [hshift, hproj_orb (n + 1) k]
      change ((n + 1 : ℤ) : ZMod (Odometer.partialProd s k)) = (proj (orb n)).1 k + 1
      rw [hproj_orb n k, Int.cast_add, Int.cast_one]
    exact congrFun hEq
  have hproj_base : proj ⟨x, Subshift.subset_hull _ rfl⟩ = 0 := by
    have hx0 : (⟨x, Subshift.subset_hull _ rfl⟩ : X) = orb 0 := Subtype.ext (shift_zero x).symm
    apply Subtype.ext
    funext k
    rw [hx0, hproj_orb 0 k, Int.cast_zero]
    rfl
  have hproj_surj : Function.Surjective proj := by
    have : CompactSpace (PaperLib.Dynamics.InvLimOdometer s) :=
      compactSpace_invLimOdometer_of_pos hs_pos
    have hcl_range : IsClosed (Set.range proj) := (isCompact_range hproj_cont).isClosed
    have horb_sub : Set.range (fun n : ℕ ↦
        (PaperLib.Dynamics.InvLimOdometer.addOne s)^[n] 0) ⊆ Set.range proj := by
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => exact ⟨⟨x, Subshift.subset_hull _ rfl⟩, hproj_base⟩
      | succ n ih =>
        rcases ih with ⟨y, hy⟩
        dsimp only at hy
        refine ⟨X.restrictShiftHomeomorph 1 y, ?_⟩
        change proj (X.restrictShiftHomeomorph 1 y) =
          (PaperLib.Dynamics.InvLimOdometer.addOne s)^[n + 1] 0
        rw [Function.iterate_succ_apply', ← hy]
        exact hproj_semi y
    have huniv : Set.range proj = Set.univ :=
      eq_univ_of_subset (hcl_range.closure_subset_iff.mpr horb_sub)
        (PaperLib.Dynamics.InvLimOdometer.dense_forwardOrbit_zero hs_pos).closure_eq
    exact Set.range_eq_univ.mp huniv
  have hfiber_zero : proj ⁻¹' {0} = {⟨x, Subshift.subset_hull _ rfl⟩} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hy
      have hφ0 : ∀ m : ℕ, φ m y = 0 := fun m ↦ by
        have hc0 : coord (m + 1) y = 0 :=
          congrArg (fun g : PaperLib.Dynamics.InvLimOdometer s ↦ g.1 (m + 1)) hy
        rw [← hcoord_succ_cast m y, hc0, ZMod.cast_zero]
      apply Subtype.ext
      funext n
      have hn_mem : n ∈ ⋃ m : ℕ, periodicPart x (p m) := hunion.symm ▸ mem_univ n
      rcases mem_iUnion.mp hn_mem with ⟨m, hm⟩
      have hy_cl : y ∈ Cl m 0 := hφ0 m ▸ hφ_mem m y
      have hval := hCl_per m 0 y hy_cl n hm
      have hzval : ((0 : ZMod (p m)).val : ℤ) = 0 := by
        have : NeZero (p m) := ⟨(hp.pos m).ne'⟩
        simp
      rw [hzval, sub_zero] at hval
      exact hval
    · rintro rfl
      exact hproj_base
  have hval_lt : ∀ (y : X) (k : ℕ), ((proj y).1 (k + 1)).val < p k := by
    intro y k
    have : NeZero (Odometer.partialProd s (k + 1)) :=
      ⟨(Odometer.partialProd_pos hs_pos (k + 1)).ne'⟩
    exact (partialProd_toeplitzOdometerSeq_succ hp k) ▸ ZMod.val_lt ((proj y).1 (k + 1))
  have hskeleton : ∀ (y : X) (k : ℕ),
      skeleton y.1 (p k) = shift (((proj y).1 (k + 1)).val : ℤ) (skeleton x (p k)) := by
    intro y k
    have : NeZero (p k) := ⟨(hp.pos k).ne'⟩
    have : NeZero (Odometer.partialProd s (k + 1)) :=
      ⟨(Odometer.partialProd_pos hs_pos (k + 1)).ne'⟩
    set r : ZMod (p k) := φ k y
    have hr_val : ((proj y).1 (k + 1)).val = r.val := by
      have hcast : (coord (k + 1) y).cast = r := hcoord_succ_cast k y
      have h1 : ((coord (k + 1) y).cast : ZMod (p k)).val = r.val := congrArg ZMod.val hcast
      have hlt : (coord (k + 1) y).val < p k := hval_lt y k
      change (coord (k + 1) y).val = r.val
      rw [ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at h1
      exact h1
    rw [hr_val]
    have hy_per_of_x : ∀ m : ℤ, m + (r.val : ℤ) ∈ periodicPart x (p k) →
        m ∈ periodicPart y.1 (p k) := by
      intro m hm c
      have hmc : (m + c * (p k : ℤ)) + (r.val : ℤ) ∈ periodicPart x (p k) := by
        rw [show (m + c * (p k : ℤ)) + (r.val : ℤ) = (m + (r.val : ℤ)) + c * (p k : ℤ) by ring]
        exact (periodicPart_add_mul_iff (m + (r.val : ℤ)) c).mpr hm
      have h1 := hCl_per k r y (hφ_mem k y) ((m + c * (p k : ℤ)) + (r.val : ℤ)) hmc
      have h2 := hCl_per k r y (hφ_mem k y) (m + (r.val : ℤ)) hm
      rw [add_sub_cancel_right] at h1 h2
      rw [h1, h2]
      have h3 := hm c
      rwa [show (m + (r.val : ℤ)) + c * (p k : ℤ) = (m + c * (p k : ℤ)) + (r.val : ℤ) by ring] at h3
    have hx_per_of_y : ∀ m : ℤ, m ∈ periodicPart y.1 (p k) →
        m + (r.val : ℤ) ∈ periodicPart x (p k) := by
      have hval_at : ∀ m' : ℤ, m' ∈ periodicPart y.1 (p k) → x (m' + (r.val : ℤ)) = y.1 m' := by
        intro m' hm'
        have hmem_u : m' + (r.val : ℤ) ∈ ⋃ M : ℕ, periodicPart x (p M) := hunion.symm ▸ mem_univ _
        rcases mem_iUnion.mp hmem_u with ⟨M₁, hM₁⟩
        set M : ℕ := max k M₁
        have hdiv_kM : p k ∣ p M := hp.dvd_of_le (le_max_left k M₁)
        have hper_M : m' + (r.val : ℤ) ∈ periodicPart x (p M) :=
          periodicPart_mono_dvd (hp.dvd_of_le (le_max_right k M₁)) hM₁
        have : NeZero (p M) := ⟨(hp.pos M).ne'⟩
        rcases hdiv_kM with ⟨d, hd⟩
        have hd_pos : 0 < d := by have := hp.pos M; nlinarith
        let F : Finset ℤ := (Finset.range d).image fun c : ℕ ↦ m' + (c : ℤ) * (p k : ℤ)
        let U : Set X := {z : X | ∀ t ∈ F, z.1 t = y.1 t}
        have hU_open : IsOpen U := by
          have hEq : U = ⋂ t ∈ (F : Set ℤ), ((fun z : X ↦ z.1 t) ⁻¹' {y.1 t}) := by ext z; simp [U]
          rw [hEq]
          exact F.finite_toSet.isOpen_biInter fun t _ ↦
            (isOpen_discrete {y.1 t}).preimage ((continuous_apply t).comp continuous_subtype_val)
        rcases mem_closure_iff.mp (hφ_mem M y) U hU_open (fun _ _ ↦ rfl) with
          ⟨_, hU_mem, n₀, hn₀, rfl⟩
        have hdvd_n₀ : (p M : ℤ) ∣ n₀ - ((φ M y).val : ℤ) :=
          (zmod_intCast_eq_iff_dvd' (hp.pos M) n₀ (φ M y)).mp hn₀
        have hcast_rk : ZMod.castHom ⟨d, hd⟩ (ZMod (p k)) (φ M y) = r := hφ_cast ⟨d, hd⟩ y
        have hdvd_r : (p k : ℤ) ∣ ((φ M y).val : ℤ) - (r.val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
            ZMod.natCast_zmod_val, sub_eq_zero]
          have h1 : (((φ M y).val : ℕ) : ZMod (p k)) =
              ZMod.castHom ⟨d, hd⟩ (ZMod (p k)) (φ M y) := by
            conv_rhs => rw [← ZMod.natCast_zmod_val (φ M y), map_natCast]
          rw [h1, hcast_rk]
        have hdvd_n₀_r : (p k : ℤ) ∣ n₀ - (r.val : ℤ) := by
          have hsum := dvd_add (dvd_trans (Int.ofNat_dvd.mpr ⟨d, hd⟩) hdvd_n₀) hdvd_r
          simpa [sub_add_sub_cancel] using hsum
        rcases hdvd_n₀_r with ⟨q₀, hq₀⟩
        have hdz : (0 : ℤ) < d := Nat.cast_pos.mpr hd_pos
        have hpM_eq : (p M : ℤ) = (p k : ℤ) * (d : ℤ) := by exact_mod_cast hd
        set a : ℕ := ((-q₀) % (d : ℤ)).toNat
        set b : ℤ := (-q₀) / (d : ℤ)
        have ha_lt : a < d := by
          have h1 := Int.emod_lt_of_pos (-q₀) hdz
          have h2 := Int.emod_nonneg (-q₀) hdz.ne'
          dsimp [a]; omega
        have hq_eq : -q₀ = (a : ℤ) + b * (d : ℤ) := by
          have hdiv := Int.emod_add_mul_ediv (-q₀) (d : ℤ)
          have h2 : (a : ℤ) = (-q₀) % (d : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg (-q₀) hdz.ne')
          dsimp [b]; linarith
        have ht_mem : m' + (a : ℤ) * (p k : ℤ) ∈ F :=
          Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha_lt, rfl⟩
        have hyt := hU_mem (m' + (a : ℤ) * (p k : ℤ)) ht_mem
        change x (n₀ + (m' + (a : ℤ) * (p k : ℤ))) = y.1 (m' + (a : ℤ) * (p k : ℤ)) at hyt
        rw [hm' (a : ℤ)] at hyt
        have harg : n₀ + (m' + (a : ℤ) * (p k : ℤ)) = (m' + (r.val : ℤ)) + (-b) * (p M : ℤ) := by
          rw [hpM_eq]
          linear_combination hq₀ - (p k : ℤ) * hq_eq
        rw [← hyt, harg]
        exact (hper_M (-b)).symm
      intro m hm c
      have hmc : m + c * (p k : ℤ) ∈ periodicPart y.1 (p k) :=
        (periodicPart_add_mul_iff m c).mpr hm
      have h1 := hval_at (m + c * (p k : ℤ)) hmc
      have h2 := hval_at m hm
      rw [show (m + (r.val : ℤ)) + c * (p k : ℤ) = (m + c * (p k : ℤ)) + (r.val : ℤ) by ring,
        h1, hm c, h2]
    funext m
    by_cases hm : m + (r.val : ℤ) ∈ periodicPart x (p k)
    · rw [skeleton_apply_of_mem (hy_per_of_x m hm), shift_apply, add_comm (r.val : ℤ) m,
        skeleton_apply_of_mem hm]
      have hval := hCl_per k r y (hφ_mem k y) (m + (r.val : ℤ)) hm
      rw [add_sub_cancel_right] at hval
      exact congrArg some hval
    · rw [skeleton_apply_of_notMem fun h ↦ hm (hx_per_of_y m h), shift_apply,
        add_comm (r.val : ℤ) m, skeleton_apply_of_notMem hm]
  exact ⟨proj, hproj_cont, hproj_surj, hproj_semi, hproj_base, hfiber_zero, hval_lt, hskeleton⟩

/-- Canonical almost one-to-one factor map from a Toeplitz subshift `Subshift.hull {x}`
(with essential period structure `p`) onto
`PaperLib.Dynamics.InvLimOdometer (toeplitzOdometerSeq p)`. -/
noncomputable def toeplitzFactor {x : ℤ → A} {p : ℕ → ℕ}
    (hp : IsPeriodStructure p) (hess : ∀ m : ℕ, IsEssentialPeriod x (p m))
    (hunion : (⋃ m : ℕ, periodicPart x (p m)) = Set.univ) :
    Subshift.hull ({x} : Set (ℤ → A)) →
      PaperLib.Dynamics.InvLimOdometer (toeplitzOdometerSeq p) :=
  (buildToeplitzFactorBundle hp hess hunion).proj

/-- Continuity of `Dynamics.toeplitzFactor`. -/
@[fun_prop]
theorem continuous_toeplitzFactor {x : ℤ → A} {p : ℕ → ℕ}
    (hp : IsPeriodStructure p) (hess : ∀ m : ℕ, IsEssentialPeriod x (p m))
    (hunion : (⋃ m : ℕ, periodicPart x (p m)) = Set.univ) :
    Continuous (toeplitzFactor hp hess hunion) :=
  (buildToeplitzFactorBundle hp hess hunion).continuous_proj

/-- Surjectivity of `Dynamics.toeplitzFactor`. -/
theorem surjective_toeplitzFactor {x : ℤ → A} {p : ℕ → ℕ}
    (hp : IsPeriodStructure p) (hess : ∀ m : ℕ, IsEssentialPeriod x (p m))
    (hunion : (⋃ m : ℕ, periodicPart x (p m)) = Set.univ) :
    Function.Surjective (toeplitzFactor hp hess hunion) :=
  (buildToeplitzFactorBundle hp hess hunion).surjective_proj

/-- Semiconjugacy intertwining the unit shift on `Subshift.hull {x}` with `+ 1` on
`InvLimOdometer (toeplitzOdometerSeq p)`. -/
theorem semiconj_toeplitzFactor {x : ℤ → A} {p : ℕ → ℕ}
    (hp : IsPeriodStructure p) (hess : ∀ m : ℕ, IsEssentialPeriod x (p m))
    (hunion : (⋃ m : ℕ, periodicPart x (p m)) = Set.univ) :
    Function.Semiconj (toeplitzFactor hp hess hunion)
      ((Subshift.hull ({x} : Set (ℤ → A))).restrictShiftHomeomorph 1)
      (InvLimOdometer.addOneHomeomorph (toeplitzOdometerSeq p)) :=
  (buildToeplitzFactorBundle hp hess hunion).semiconj_proj

/-- `Dynamics.toeplitzFactor` maps the generating Toeplitz sequence `x` to `0`. -/
theorem toeplitzFactor_base {x : ℤ → A} {p : ℕ → ℕ}
    (hp : IsPeriodStructure p) (hess : ∀ m : ℕ, IsEssentialPeriod x (p m))
    (hunion : (⋃ m : ℕ, periodicPart x (p m)) = Set.univ) :
    toeplitzFactor hp hess hunion ⟨x, Subshift.subset_hull _ rfl⟩ = 0 :=
  (buildToeplitzFactorBundle hp hess hunion).proj_base

/-- The fiber of `Dynamics.toeplitzFactor` over `0` is the singleton `{x}`. -/
theorem toeplitzFactor_fiber_zero {x : ℤ → A} {p : ℕ → ℕ}
    (hp : IsPeriodStructure p) (hess : ∀ m : ℕ, IsEssentialPeriod x (p m))
    (hunion : (⋃ m : ℕ, periodicPart x (p m)) = Set.univ) :
    toeplitzFactor hp hess hunion ⁻¹' {0} = {⟨x, Subshift.subset_hull _ rfl⟩} :=
  (buildToeplitzFactorBundle hp hess hunion).fiber_zero

/-- Shifted skeleton identity: for every $y \in \overline{\mathcal{O}(x)}$ and $k \in \mathbb{N}$,
$S_{p_k}(y) = \sigma^{j_k} S_{p_k}(x)$ where $j_k = (\pi(y))_{k+1}.\mathrm{val} < p_k$. -/
theorem skeleton_eq_shift_of_mem_hull {x : ℤ → A} {p : ℕ → ℕ}
    (hp : IsPeriodStructure p) (hess : ∀ m : ℕ, IsEssentialPeriod x (p m))
    (hunion : (⋃ m : ℕ, periodicPart x (p m)) = Set.univ)
    (y : Subshift.hull ({x} : Set (ℤ → A))) (k : ℕ) :
    ((toeplitzFactor hp hess hunion y).1 (k + 1)).val < p k ∧
      skeleton y.1 (p k) =
        shift (((toeplitzFactor hp hess hunion y).1 (k + 1)).val : ℤ) (skeleton x (p k)) :=
  ⟨(buildToeplitzFactorBundle hp hess hunion).coord_succ_val_lt y k,
   (buildToeplitzFactorBundle hp hess hunion).skeleton_eq y k⟩

end FactorConstruction

end Dynamics

namespace Topology

/-- Any continuous surjective semiconjugacy $\pi : (X, T) \to (Y, S)$ from a minimal compact
metrizable homeomorphism system onto a Hausdorff system possessing at least one singleton fiber is
almost one-to-one. -/
theorem IsAlmostOneToOne.of_isMinimal_singleton_fiber {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [TopologicalSpace Y] [T2Space Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y}
    (hmin : T.IsMinimal) (hcont : Continuous π) (hsurj : Function.Surjective π)
    (hsemi : Function.Semiconj π T S) {x₀ : X} (hfib : π ⁻¹' {π x₀} = {x₀}) :
    IsAlmostOneToOne π := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let Ω : Set X := {x : X | π ⁻¹' {π x} = {x}}
  have hΩ_dense : Dense Ω := by
    have horb_sub : Set.range (fun n : ℤ ↦ (T ^ n) x₀) ⊆ Ω := by
      rintro _ ⟨n, rfl⟩
      ext z
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hz
        have h1 : π ((T ^ (-n)) z) = π x₀ := by
          rw [Homeomorph.semiconj_zpow hsemi (-n) z, hz,
            ← Homeomorph.semiconj_zpow hsemi (-n) ((T ^ n) x₀), ← Homeomorph.mul_apply,
            ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
        have h2 : (T ^ (-n)) z ∈ π ⁻¹' {π x₀} := h1
        rw [hfib, mem_singleton_iff] at h2
        calc
          z = (T ^ n) ((T ^ (-n)) z) := by
            rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
          _ = (T ^ n) x₀ := congrArg (T ^ n) h2
      · rintro rfl
        rfl
    exact (Homeomorph.isMinimal_iff_forall_dense_orbit.mp hmin x₀).mono horb_sub
  let U : ℕ → Set X := fun n ↦ {x : X | Metric.diam (π ⁻¹' {π x}) < 1 / ((n : ℝ) + 1)}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := by
    intro n
    rw [isOpen_iff_mem_nhds]
    intro x hx
    set D : ℝ := Metric.diam (π ⁻¹' {π x})
    set E : ℝ := 1 / ((n : ℝ) + 1)
    have hx' : D < E := hx
    let δ : ℝ := (E - D) / 3
    have hδ_eq : δ = (E - D) / 3 := rfl
    have hδ_pos : 0 < δ := by linarith
    let W : Set X := ⋃ w ∈ π ⁻¹' {π x}, Metric.ball w δ
    have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    let F : Set X := Wᶜ
    have hF_cl : IsClosed F := hW_open.isClosed_compl
    have hπF_cl : IsClosed (π '' F) := (hF_cl.isCompact.image hcont).isClosed
    have hx_notMem : π x ∉ π '' F := by
      rintro ⟨z, hzF, hπz⟩
      apply hzF
      exact mem_biUnion hπz (Metric.mem_ball_self hδ_pos)
    refine Filter.mem_of_superset ((hπF_cl.isOpen_compl.preimage hcont).mem_nhds hx_notMem) ?_
    intro x' hx''
    have hsub : π ⁻¹' {π x'} ⊆ W := by
      intro z hz
      by_contra hzF
      exact hx'' ⟨z, hzF, hz⟩
    have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
    have hdiam_le : Metric.diam (π ⁻¹' {π x'}) ≤ D + 2 * δ := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) fun z₁ hz₁ z₂ hz₂ ↦ ?_
      rcases mem_iUnion₂.mp (hsub hz₁) with ⟨w₁, hw₁, hzw₁⟩
      rcases mem_iUnion₂.mp (hsub hz₂) with ⟨w₂, hw₂, hzw₂⟩
      rw [Metric.mem_ball] at hzw₁ hzw₂
      have hw12 : dist w₁ w₂ ≤ D :=
        Metric.dist_le_diam_of_mem ((isClosed_singleton.preimage hcont).isCompact.isBounded)
          hw₁ hw₂
      have htri : dist z₁ z₂ ≤ dist z₁ w₁ + dist w₁ w₂ + dist w₂ z₂ :=
        dist_triangle4 z₁ w₁ w₂ z₂
      rw [dist_comm w₂ z₂] at htri
      linarith
    change Metric.diam (π ⁻¹' {π x'}) < E
    linarith
  have hΩ_eq : Ω = ⋂ n : ℕ, U n := by
    ext x
    simp only [Ω, U, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h n
      rw [h, Metric.diam_singleton]
      positivity
    · intro hall
      have hdiam0 : Metric.diam (π ⁻¹' {π x}) = 0 := by
        apply le_antisymm _ Metric.diam_nonneg
        apply le_of_forall_pos_le_add
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have h1 : 1 / ((n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hεn : 1 < ε * (n : ℝ) := mul_comm ε (n : ℝ) ▸ (div_lt_iff₀ hε).mp hn
          nlinarith
        linarith [hall n]
      ext z
      refine ⟨fun hz ↦ mem_singleton_iff.mpr (dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)),
        fun hz ↦ (mem_singleton_iff.mp hz) ▸ mem_singleton (π x)⟩
      calc
        dist z x ≤ Metric.diam (π ⁻¹' {π x}) :=
          Metric.dist_le_diam_of_mem ((isClosed_singleton.preimage hcont).isCompact.isBounded)
            hz (mem_singleton (π x))
        _ = 0 := hdiam0
  refine ⟨hcont, hsurj, Ω, hΩ_dense, ?_, fun x hx ↦ hx⟩
  rw [hΩ_eq]
  exact IsGδ.iInter_of_isOpen hU_open

end Topology

namespace Dynamics

section FactorProperties

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]

/-- `Dynamics.toeplitzFactor` is an almost one-to-one factor map when `x` is Toeplitz. -/
theorem isAlmostOneToOne_toeplitzFactor {x : ℤ → A} (hx : IsToeplitzPoint x) {p : ℕ → ℕ}
    (hp : IsPeriodStructure p) (hess : ∀ m : ℕ, IsEssentialPeriod x (p m))
    (hunion : (⋃ m : ℕ, periodicPart x (p m)) = Set.univ) :
    Topology.IsAlmostOneToOne (toeplitzFactor hp hess hunion) := by
  have hs_pos : ∀ k : ℕ, 0 < toeplitzOdometerSeq p k := toeplitzOdometerSeq_pos hp
  have : CompactSpace (PaperLib.Dynamics.InvLimOdometer (toeplitzOdometerSeq p)) :=
    compactSpace_invLimOdometer_of_pos hs_pos
  have hfib : toeplitzFactor hp hess hunion ⁻¹'
      {toeplitzFactor hp hess hunion ⟨x, Subshift.subset_hull _ rfl⟩} =
      {⟨x, Subshift.subset_hull _ rfl⟩} := by
    rw [toeplitzFactor_base, toeplitzFactor_fiber_zero]
  exact Topology.IsAlmostOneToOne.of_isMinimal_singleton_fiber
    hx.isToeplitz_hull.isMinimal_restrictShiftHomeomorph
    (continuous_toeplitzFactor hp hess hunion)
    (surjective_toeplitzFactor hp hess hunion)
    (semiconj_toeplitzFactor hp hess hunion)
    hfib

end FactorProperties

/-- `Dynamics.toeplitzFactor` exhibits `(InvLimOdometer (toeplitzOdometerSeq p), +1)` as the
maximal equicontinuous factor of `(Subshift.hull {x}, σ)`. -/
theorem isMaximalEquicontinuousFactor_toeplitzFactor {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] {x : ℤ → A} (hx : IsToeplitzPoint x)
    {p : ℕ → ℕ} (hp : IsPeriodStructure p) (hess : ∀ m : ℕ, IsEssentialPeriod x (p m))
    (hunion : (⋃ m : ℕ, periodicPart x (p m)) = Set.univ) :
    IsMaximalEquicontinuousFactor
      ((Subshift.hull ({x} : Set (ℤ → A))).restrictShiftHomeomorph 1)
      (InvLimOdometer.addOneHomeomorph (toeplitzOdometerSeq p))
      (toeplitzFactor hp hess hunion) := by
  have hs_pos : ∀ k : ℕ, 0 < toeplitzOdometerSeq p k := toeplitzOdometerSeq_pos hp
  have : CompactSpace (PaperLib.Dynamics.InvLimOdometer (toeplitzOdometerSeq p)) :=
    compactSpace_invLimOdometer_of_pos hs_pos
  exact (isAlmostOneToOne_toeplitzFactor hx hp hess hunion).isMaximalEquicontinuousFactor
    hx.isToeplitz_hull.isMinimal_restrictShiftHomeomorph
    (semiconj_toeplitzFactor hp hess hunion)
    (InvLimOdometer.isUniformEquicontinuous_addOne _)

end Dynamics

namespace SymbolicDynamics.FullShift

section ToeplitzAutProperties

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]

/-- Any two dynamical endomorphisms of a Toeplitz subshift over a finite discrete alphabet commute.
-/
theorem Subshift.IsToeplitz.dynEnd_comm {X : Subshift A ℤ} (hX : X.IsToeplitz)
    (φ ψ : Dynamics.DynEnd (X.restrictShiftHomeomorph 1)) :
    φ * ψ = ψ * φ := by
  let _ : UniformSpace A := (⊥ : UniformSpace A).replaceTopology DiscreteTopology.eq_bot
  have : DiscreteUniformity A := ⟨UniformSpace.ext rfl⟩
  obtain ⟨x, _, hx, rfl⟩ := hX
  obtain ⟨p, _, hp, hess, hunion⟩ := Dynamics.IsToeplitzPoint.exists_essentialPeriodStructure_one hx
  let s := Dynamics.toeplitzOdometerSeq p
  have hs_pos : ∀ k : ℕ, 0 < s k := Dynamics.toeplitzOdometerSeq_pos hp
  have : CompactSpace (PaperLib.Dynamics.InvLimOdometer s) :=
    PaperLib.Dynamics.compactSpace_invLimOdometer_of_pos hs_pos
  have ha11 := Dynamics.isAlmostOneToOne_toeplitzFactor hx hp hess hunion
  have hprox := ha11.isProximalExtension hx.isToeplitz_hull.isMinimal_restrictShiftHomeomorph
    (Dynamics.semiconj_toeplitzFactor hp hess hunion)
  have hmef := Dynamics.isMaximalEquicontinuousFactor_toeplitzFactor hx hp hess hunion
  have hinj := Dynamics.DynEnd.factorHom_injective_of_isProximalExtension
    hx.isToeplitz_hull.isMinimal_restrictShiftHomeomorph hprox hmef
  apply hinj
  rw [map_mul, map_mul]
  exact Dynamics.DynEnd.comm_of_isMinimal_of_uniformEquicontinuous
    (Dynamics.InvLimOdometer.isMinimal_addOneHomeomorph hs_pos)
    (Dynamics.InvLimOdometer.isUniformEquicontinuous_addOne s)
    (Dynamics.DynEnd.factorHom hmef φ) (Dynamics.DynEnd.factorHom hmef ψ)

/-- The automorphism group of any Toeplitz subshift over a finite discrete alphabet is commutative.
-/
theorem Subshift.IsToeplitz.dynAut_comm {X : Subshift A ℤ} (hX : X.IsToeplitz)
    (φ ψ : Dynamics.DynAut (X.restrictShiftHomeomorph 1)) :
    φ * ψ = ψ * φ := by
  apply Dynamics.DynAut.toDynEnd_injective
  rw [map_mul, map_mul]
  exact hX.dynEnd_comm φ.toDynEnd ψ.toDynEnd

end ToeplitzAutProperties

end SymbolicDynamics.FullShift

end ToeplitzOdometerFactor

end
