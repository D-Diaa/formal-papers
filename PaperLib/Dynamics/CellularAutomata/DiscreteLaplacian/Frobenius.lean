module

public import PaperLib.Dynamics.CellularAutomata.DiscreteLaplacian.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Prime-Power Frobenius Replication for Discrete Mask Laplacians

This module establishes the Frobenius replication identity for discrete mask Laplacians over prime
finite fields `ZMod p` (`[Fact p.Prime]`), together with disjoint support decompositions, exact
tile extraction and coefficient normalization, existence of separated Frobenius scales on
torsion-free abelian groups, and the explicit rectangular threshold on `ℤ × ℤ`.

## Main definitions

* `PaperLib.Dynamics.activeShifts`, `PaperLib.Dynamics.replicaCoeff`: the active shift vectors (`M`
  if `p ∣ M.card`, `insert 0 M` otherwise) and their nonzero coefficients in `ZMod p`.

## Main results

* `PaperLib.Dynamics.replicaCoeff_ne_zero`: nonvanishing of replica coefficients on `activeShifts`.
* `PaperLib.Dynamics.laplacianOp_pow_prime_pow`, `PaperLib.Dynamics.laplacianMap_pow_prime_pow`:
  the Frobenius identity `L_M ^ (p ^ m) = ∑ a ∈ M, S_{p ^ m • a} - (M.card : ZMod p) • I`.
* `PaperLib.Dynamics.laplacianOp_pow_prime_pow_eq_sum_activeShifts`,
  `PaperLib.Dynamics.laplacianOp_add_prime_pow`: replica expansion over `activeShifts p M` and
  shifted Frobenius replication at `t₀ + p ^ m`.
* `PaperLib.Dynamics.support_laplacianOp_pow_prime_pow_of_pairwiseDisjoint`,
  `PaperLib.Dynamics.laplacianOp_pow_prime_pow_apply_add`,
  `PaperLib.Dynamics.inv_mul_laplacianOp_pow_prime_pow_apply_add`: disjoint support decomposition
  and exact seed recovery by coefficient inverse scaling on separated tiles.
* `PaperLib.Dynamics.exists_pairwiseDisjoint_translates`,
  `PaperLib.Dynamics.pairwiseDisjoint_translates_rect`: existence of separated Frobenius scales on
  any torsion-free abelian group and the explicit `max w h ≤ p ^ m` bound on `ℤ × ℤ`.

## References

* O. Martin, A. M. Odlyzko, and S. Wolfram, *Algebraic properties of cellular automata*,
  Comm. Math. Phys. **93** (1984), no. 2, 219–258, `doi:10.1007/bf01223745`.
* R. Lidl and H. Niederreiter, *Finite Fields*, Encyclopedia of Mathematics and its Applications,
  Cambridge University Press, 1996, `doi:10.1017/cbo9780511525926`.
-/

public section

namespace PaperLib.Dynamics

open Pointwise

/-! ### Active shifts and Frobenius operator identity -/

section FrobeniusAlgebra

private lemma commute_add_pow_prime {A : Type*} [Semiring A] {p : ℕ} (hp : p.Prime)
    (hpA : (p : A) = 0) {x y : A} (hcomm : Commute x y) :
    (x + y) ^ p = x ^ p + y ^ p := by
  rw [hcomm.add_pow p]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    mul_one]
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hsplit : ∑ m ∈ Finset.range p, x ^ m * y ^ (p - m) * ↑(p.choose m) =
      y ^ p + ∑ m ∈ Finset.range q, x ^ (m + 1) * y ^ (p - (m + 1)) * ↑(p.choose (m + 1)) := by
    rw [hq, Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  have hmid :
      ∑ m ∈ Finset.range q, x ^ (m + 1) * y ^ (p - (m + 1)) * ↑(p.choose (m + 1)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    obtain ⟨k, hk⟩ := hp.dvd_choose_self (Nat.succ_ne_zero m) (by omega : m + 1 < p)
    rw [hk, Nat.cast_mul, hpA, zero_mul, mul_zero]
  rw [hmid, add_zero, add_comm]

private lemma commute_add_pow_prime_pow {A : Type*} [Semiring A] {p : ℕ} (hp : p.Prime)
    (hpA : (p : A) = 0) {x y : A} (hcomm : Commute x y) (m : ℕ) :
    (x + y) ^ (p ^ m) = x ^ (p ^ m) + y ^ (p ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, commute_add_pow_prime hp hpA (hcomm.pow_pow (p ^ m) (p ^ m)),
      ← pow_mul, ← pow_mul]

private lemma neg_pow_prime_pow {A : Type*} [Ring A] {p : ℕ} (hp : p.Prime)
    (hpA : (p : A) = 0) (y : A) (m : ℕ) :
    (-y) ^ (p ^ m) = -(y ^ (p ^ m)) := by
  cases m with
  | zero => simp
  | succ m =>
    by_cases hp2 : p = 2
    · subst hp2
      have hneg : ∀ z : A, -z = z := fun z ↦ by
        have h2 : (2 : A) * z = 0 := by simpa using congr_arg (· * z) hpA
        rw [two_mul] at h2
        exact (eq_neg_of_add_eq_zero_left h2).symm
      rw [hneg y, hneg (y ^ (2 ^ (m + 1)))]
    · exact (hp.odd_of_ne_two hp2).pow.neg_pow y

private lemma commute_sub_pow_prime_pow {A : Type*} [Ring A] {p : ℕ} (hp : p.Prime)
    (hpA : (p : A) = 0) {x y : A} (hcomm : Commute x y) (m : ℕ) :
    (x - y) ^ (p ^ m) = x ^ (p ^ m) - y ^ (p ^ m) := by
  rw [sub_eq_add_neg, commute_add_pow_prime_pow hp hpA hcomm.neg_right m,
    neg_pow_prime_pow hp hpA y m, ← sub_eq_add_neg]

private lemma sum_pow_prime_pow_of_pairwise_commute {ι A : Type*} [Semiring A] {p : ℕ}
    (hp : p.Prime) (hpA : (p : A) = 0) (s : Finset ι) (f : ι → A)
    (hcomm : ∀ a ∈ s, ∀ b ∈ s, Commute (f a) (f b)) (m : ℕ) :
    (∑ a ∈ s, f a) ^ (p ^ m) = ∑ a ∈ s, f a ^ (p ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp0 : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
    simp [zero_pow hp0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_comm : Commute (f a) (∑ b ∈ s, f b) :=
      Commute.sum_right s _ (f a) fun b hb ↦
        hcomm a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
    rw [commute_add_pow_prime_pow hp hpA ha_comm m]
    congr 1
    exact ih fun b hb c hc ↦
      hcomm b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)

private lemma zmod_pow_prime_pow {p : ℕ} [Fact p.Prime] (c : ZMod p) (m : ℕ) :
    c ^ (p ^ m) = c := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

variable {G : Type*} [AddCommGroup G]

/-- Active shift set for `laplacianOp M` over `ZMod p`: `M` when `p ∣ M.card`, and `insert 0 M`
when `p` does not divide `M.card`. -/
def activeShifts (p : ℕ) [DecidableEq G] (M : Finset G) : Finset G :=
  if p ∣ M.card then M else insert 0 M

/-- Definitional expansion of `activeShifts`. -/
theorem activeShifts_def (p : ℕ) [DecidableEq G] (M : Finset G) :
    activeShifts p M = if p ∣ M.card then M else insert 0 M := by rfl

/-- Replica coefficient in `ZMod p` associated with shift vector `v : G` for mask `M`: `1` for
`v ∈ M`, `-(M.card : ZMod p)` for `v = 0` (when `0 ∉ M`), and `0` otherwise. -/
def replicaCoeff (p : ℕ) [DecidableEq G] (M : Finset G) (v : G) : ZMod p :=
  if v ∈ M then 1 else if v = 0 then -(M.card : ZMod p) else 0

/-- Definitional expansion of `replicaCoeff`. -/
theorem replicaCoeff_def (p : ℕ) [DecidableEq G] (M : Finset G) (v : G) :
    replicaCoeff p M v = if v ∈ M then 1 else if v = 0 then -(M.card : ZMod p) else 0 := by rfl

/-- Every active shift vector carries a nonzero replica coefficient in `ZMod p` provided
`0 ∉ M`. -/
theorem replicaCoeff_ne_zero {p : ℕ} [Fact p.Prime] [DecidableEq G] {M : Finset G}
    (h0 : (0 : G) ∉ M) {v : G} (hv : v ∈ activeShifts p M) :
    replicaCoeff p M v ≠ 0 := by
  by_cases hdvd : p ∣ M.card
  · simp only [activeShifts_def, hdvd, ↓reduceIte] at hv
    simp [replicaCoeff_def, hv]
  · simp only [activeShifts_def, hdvd, ↓reduceIte, Finset.mem_insert] at hv
    rcases hv with rfl | hvM
    · simp only [replicaCoeff_def, h0, ↓reduceIte, neg_ne_zero]
      intro hzero
      exact hdvd ((ZMod.natCast_eq_zero_iff M.card p).mp hzero)
    · simp [replicaCoeff_def, hvM]

/-- Prime-power Frobenius identity for `laplacianOp M` on finitely supported configurations
`G →₀ ZMod p`: `L_M ^ (p ^ m) = ∑ a ∈ M, S_{p ^ m • a} - (M.card : ZMod p) • 1`. -/
theorem laplacianOp_pow_prime_pow {p : ℕ} [Fact p.Prime] (M : Finset G) (m : ℕ) :
    laplacianOp (G := G) (R := ZMod p) M ^ (p ^ m) =
      ∑ a ∈ M, shiftOp (R := ZMod p) (p ^ m • a) -
        (M.card : ZMod p) • (1 : Module.End (ZMod p) (G →₀ ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hpA : ((p : ℕ) : Module.End (ZMod p) (G →₀ ZMod p)) = 0 := by
    ext u x
    simp
  rw [laplacianOp_def]
  have hcomm : Commute (∑ a ∈ M, shiftOp (G := G) (R := ZMod p) a)
      ((M.card : ZMod p) • (1 : Module.End (ZMod p) (G →₀ ZMod p))) :=
    Commute.smul_right (Commute.one_right _) _
  rw [commute_sub_pow_prime_pow hp hpA hcomm m]
  have hsum : (∑ a ∈ M, shiftOp (G := G) (R := ZMod p) a) ^ (p ^ m) =
      ∑ a ∈ M, shiftOp (R := ZMod p) (p ^ m • a) := by
    rw [sum_pow_prime_pow_of_pairwise_commute hp hpA M _ (fun a _ b _ ↦ commute_shiftOp a b) m]
    refine Finset.sum_congr rfl fun a _ ↦ shiftOp_pow a (p ^ m)
  have hscal : ((M.card : ZMod p) • (1 : Module.End (ZMod p) (G →₀ ZMod p))) ^ (p ^ m) =
      (M.card : ZMod p) • (1 : Module.End (ZMod p) (G →₀ ZMod p)) := by
    rw [smul_pow, one_pow, zmod_pow_prime_pow]
  rw [hsum, hscal]

/-- Prime-power Frobenius identity for `laplacianMap M` on all configurations `G → ZMod p`:
`L_M ^ (p ^ m) = ∑ a ∈ M, S_{p ^ m • a} - (M.card : ZMod p) • 1`. -/
theorem laplacianMap_pow_prime_pow {p : ℕ} [Fact p.Prime] (M : Finset G) (m : ℕ) :
    laplacianMap (G := G) (R := ZMod p) M ^ (p ^ m) =
      ∑ a ∈ M, shiftMap (R := ZMod p) (p ^ m • a) -
        (M.card : ZMod p) • (1 : Module.End (ZMod p) (G → ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hpA : ((p : ℕ) : Module.End (ZMod p) (G → ZMod p)) = 0 := by
    ext u x
    simp
  rw [laplacianMap_def]
  have hcomm : Commute (∑ a ∈ M, shiftMap (G := G) (R := ZMod p) a)
      ((M.card : ZMod p) • (1 : Module.End (ZMod p) (G → ZMod p))) :=
    Commute.smul_right (Commute.one_right _) _
  rw [commute_sub_pow_prime_pow hp hpA hcomm m]
  have hsum : (∑ a ∈ M, shiftMap (G := G) (R := ZMod p) a) ^ (p ^ m) =
      ∑ a ∈ M, shiftMap (R := ZMod p) (p ^ m • a) := by
    rw [sum_pow_prime_pow_of_pairwise_commute hp hpA M _ (fun a _ b _ ↦ commute_shiftMap a b) m]
    refine Finset.sum_congr rfl fun a _ ↦ shiftMap_pow a (p ^ m)
  have hscal : ((M.card : ZMod p) • (1 : Module.End (ZMod p) (G → ZMod p))) ^ (p ^ m) =
      (M.card : ZMod p) • (1 : Module.End (ZMod p) (G → ZMod p)) := by
    rw [smul_pow, one_pow, zmod_pow_prime_pow]
  rw [hsum, hscal]

private lemma sum_shiftOp_apply {R : Type*} [CommRing R]
    (s : Finset G) (f : G → G) (u : G →₀ R) :
    (∑ a ∈ s, shiftOp (R := R) (f a)) u = ∑ a ∈ s, shiftOp (R := R) (f a) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply, ih]

/-- Replica decomposition of `(laplacianOp M ^ (p ^ m)) u₀` as a weighted sum over
`activeShifts p M`. -/
theorem laplacianOp_pow_prime_pow_eq_sum_activeShifts {p : ℕ} [Fact p.Prime] [DecidableEq G]
    {M : Finset G} (h0 : (0 : G) ∉ M) (m : ℕ) (u₀ : G →₀ ZMod p) :
    (laplacianOp (G := G) (R := ZMod p) M ^ (p ^ m)) u₀ =
      ∑ v ∈ activeShifts p M, replicaCoeff p M v • shiftOp (R := ZMod p) (p ^ m • v) u₀ := by
  rw [laplacianOp_pow_prime_pow, LinearMap.sub_apply, sum_shiftOp_apply, LinearMap.smul_apply,
    one_apply_eq_self]
  by_cases hdvd : p ∣ M.card
  · have hcard0 : (M.card : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M.card p).mpr hdvd
    simp only [activeShifts_def, hdvd, ↓reduceIte, hcard0, zero_smul, sub_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp [replicaCoeff_def, ha]
  · simp only [activeShifts_def, hdvd, ↓reduceIte, Finset.sum_insert h0, smul_zero, shiftOp_zero,
      one_apply_eq_self, replicaCoeff_def, h0, ↓reduceIte, sub_eq_add_neg, add_comm]
    congr 1
    · rw [neg_smul]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp [ha]

/-- Shifted Frobenius replication at time `t₀ + p ^ m`:
`(laplacianOp M ^ (t₀ + p ^ m)) u₀ = ∑ a ∈ M, shiftOp (p ^ m • a) ((laplacianOp M ^ t₀) u₀) -
  (M.card : ZMod p) • (laplacianOp M ^ t₀) u₀`. -/
theorem laplacianOp_add_prime_pow {p : ℕ} [Fact p.Prime] (M : Finset G) (t₀ m : ℕ)
    (u₀ : G →₀ ZMod p) :
    (laplacianOp (G := G) (R := ZMod p) M ^ (t₀ + p ^ m)) u₀ =
      ∑ a ∈ M, shiftOp (R := ZMod p) (p ^ m • a) ((laplacianOp (R := ZMod p) M ^ t₀) u₀) -
        (M.card : ZMod p) • (laplacianOp (R := ZMod p) M ^ t₀) u₀ := by
  rw [add_comm, pow_add, mul_apply_eq_comp, laplacianOp_pow_prime_pow, LinearMap.sub_apply,
    sum_shiftOp_apply, LinearMap.smul_apply, one_apply_eq_self]

end FrobeniusAlgebra

/-! ### Spatial separation and exact tile extraction -/

section Separation

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma finsupp_support_finset_sum_subset {ι α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) :
    (∑ a ∈ s, f a).support ⊆ s.biUnion fun a ↦ (f a).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact Finsupp.support_add.trans (Finset.union_subset_union (Finset.Subset.refl _) ih)

private lemma finsupp_support_sum_of_pairwiseDisjoint {ι α M : Type*}
    [DecidableEq α] [AddCommMonoid M] (s : Finset ι) (f : ι → α →₀ M)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a).support (f b).support) :
    (∑ a ∈ s, f a).support = s.biUnion fun a ↦ (f a).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj_sum : Disjoint (f a).support (∑ b ∈ s, f b).support := by
      refine Disjoint.mono_right (finsupp_support_finset_sum_subset s f) ?_
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun hab ↦ ha (hab ▸ hb))
    rw [Finset.sum_insert ha, Finsupp.support_add_eq hdisj_sum, Finset.biUnion_insert]
    congr 1
    exact ih fun b hb c hc hbc ↦
      hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc

private lemma finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (x : α) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- When the translated supports `{u₀.support + {p ^ m • v} | v ∈ activeShifts p M}` are pairwise
disjoint, the support of `(laplacianOp M ^ (p ^ m)) u₀` is their disjoint union. -/
theorem support_laplacianOp_pow_prime_pow_of_pairwiseDisjoint {p : ℕ} [Fact p.Prime]
    {M : Finset G} (h0 : (0 : G) ∉ M) (m : ℕ) (u₀ : G →₀ ZMod p)
    (hdisj : (activeShifts p M : Set G).Pairwise fun v w ↦
      Disjoint (u₀.support + {p ^ m • v}) (u₀.support + {p ^ m • w})) :
    ((laplacianOp (G := G) (R := ZMod p) M ^ (p ^ m)) u₀).support =
      (activeShifts p M).biUnion fun v ↦ u₀.support + {p ^ m • v} := by
  rw [laplacianOp_pow_prime_pow_eq_sum_activeShifts h0 m u₀]
  have hsupp_term : ∀ v ∈ activeShifts p M,
      (replicaCoeff p M v • shiftOp (R := ZMod p) (p ^ m • v) u₀).support =
        u₀.support + {p ^ m • v} := by
    intro v hv
    rw [Finsupp.support_smul_eq (replicaCoeff_ne_zero h0 hv), support_shiftOp]
  rw [finsupp_support_sum_of_pairwiseDisjoint]
  · exact Finset.biUnion_congr rfl hsupp_term
  · intro v hv w hw hvw
    rw [hsupp_term v hv, hsupp_term w hw]
    exact hdisj hv hw hvw

/-- Pointwise replica value on a separated tile: if `y + p ^ m • v ∉ u₀.support + {p ^ m • w}`
for all `w ∈ activeShifts p M` with `w ≠ v`, then
`(laplacianOp M ^ (p ^ m)) u₀ (y + p ^ m • v) = replicaCoeff p M v * u₀ y`. -/
theorem laplacianOp_pow_prime_pow_apply_add {p : ℕ} [Fact p.Prime] {M : Finset G}
    (h0 : (0 : G) ∉ M) (m : ℕ) (u₀ : G →₀ ZMod p) {v : G} (hv : v ∈ activeShifts p M) (y : G)
    (hsep : ∀ w ∈ activeShifts p M, w ≠ v → y + p ^ m • v ∉ u₀.support + {p ^ m • w}) :
    (laplacianOp (G := G) (R := ZMod p) M ^ (p ^ m)) u₀ (y + p ^ m • v) =
      replicaCoeff p M v * u₀ y := by
  rw [laplacianOp_pow_prime_pow_eq_sum_activeShifts h0 m u₀, finset_sum_finsupp_apply,
    Finset.sum_eq_single v]
  · simp [smul_eq_mul]
  · intro w hw hwv
    have hnot : y + p ^ m • v ∉ (shiftOp (R := ZMod p) (p ^ m • w) u₀).support := by
      rw [support_shiftOp]
      exact hsep w hw hwv
    have hzero : shiftOp (R := ZMod p) (p ^ m • w) u₀ (y + p ^ m • v) = 0 :=
      Finsupp.notMem_support_iff.mp hnot
    rw [Finsupp.smul_apply, hzero, smul_zero]
  · intro hvn
    exact absurd hv hvn

/-- Exact noiseless seed recovery from any separated tile: if `W : Finset G` contains
`u₀.support` and the translated windows `{W + {p ^ m • v} | v ∈ activeShifts p M}` are pairwise
disjoint, then normalizing `(laplacianOp M ^ (p ^ m)) u₀ (y + p ^ m • v)` by
`(replicaCoeff p M v)⁻¹` recovers `u₀ y` for every `y ∈ W`. -/
theorem inv_mul_laplacianOp_pow_prime_pow_apply_add {p : ℕ} [Fact p.Prime] {M : Finset G}
    (h0 : (0 : G) ∉ M) (m : ℕ) (u₀ : G →₀ ZMod p) (W : Finset G) (hW : u₀.support ⊆ W)
    (hdisj : (activeShifts p M : Set G).Pairwise fun v w ↦
      Disjoint (W + {p ^ m • v}) (W + {p ^ m • w}))
    {v : G} (hv : v ∈ activeShifts p M) {y : G} (hy : y ∈ W) :
    (replicaCoeff p M v)⁻¹ *
        (laplacianOp (G := G) (R := ZMod p) M ^ (p ^ m)) u₀ (y + p ^ m • v) =
      u₀ y := by
  have hsep : ∀ w ∈ activeShifts p M, w ≠ v → y + p ^ m • v ∉ u₀.support + {p ^ m • w} := by
    intro w hw hwv hmem
    have hy_mem : y + p ^ m • v ∈ W + {p ^ m • v} :=
      Finset.mem_add.mpr ⟨y, hy, p ^ m • v, Finset.mem_singleton_self _, rfl⟩
    have hw_mem : y + p ^ m • v ∈ W + {p ^ m • w} :=
      Finset.add_subset_add_right hW hmem
    exact Finset.disjoint_left.mp (hdisj hv hw hwv.symm) hy_mem hw_mem
  rw [laplacianOp_pow_prime_pow_apply_add h0 m u₀ hv y hsep, ← mul_assoc,
    inv_mul_cancel₀ (replicaCoeff_ne_zero h0 hv), one_mul]

/-- On any torsion-free abelian group `G`, for every finite mask `M` and finite window `W`,
sufficiently large prime-power scales `p ^ m` yield pairwise disjoint translates
`{W + {p ^ m • v} | v ∈ activeShifts p M}`. -/
theorem exists_pairwiseDisjoint_translates {p : ℕ} [Fact p.Prime] [IsAddTorsionFree G]
    (M W : Finset G) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, (activeShifts p M : Set G).Pairwise fun v w ↦
      Disjoint (W + {p ^ m • v}) (W + {p ^ m • w}) := by
  classical
  let diff : Finset G := W - W
  have hfin : ∀ v w : G, v ≠ w → {n : ℕ | n • (v - w) ∈ diff}.Finite := by
    intro v w hvw
    have hinj : Function.Injective (fun n : ℕ ↦ n • (v - w)) := by
      have hmono : ∀ a b : ℕ, a ≤ b → a • (v - w) = b • (v - w) → a = b := by
        intro a b hab h
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        rw [add_nsmul, left_eq_add] at h
        have hk : k = 0 := (nsmul_eq_zero_iff_left (sub_ne_zero.mpr hvw)).mp h
        omega
      intro n₁ n₂ hn
      rcases le_total n₁ n₂ with hle | hle
      · exact hmono n₁ n₂ hle hn
      · exact (hmono n₂ n₁ hle hn.symm).symm
    exact diff.finite_toSet.preimage hinj.injOn
  have hex : ∀ s : Finset (G × G), (∀ x ∈ s, x.1 ≠ x.2) →
      ∃ N : ℕ, ∀ x ∈ s, ∀ n : ℕ, n • (x.1 - x.2) ∈ diff → n ≤ N := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun x hx ↦ absurd hx (Finset.notMem_empty _)⟩
    | insert x s _ ih =>
      obtain ⟨N₁, hN₁⟩ := ih fun y hy ↦ hs y (Finset.mem_insert_of_mem hy)
      have hxne : x.1 ≠ x.2 := hs x (Finset.mem_insert_self x s)
      obtain ⟨N₂, hN₂⟩ := (hfin x.1 x.2 hxne).bddAbove
      refine ⟨max N₁ N₂, fun y hy n hn ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact le_trans (hN₂ hn) (le_max_right N₁ N₂)
      · exact le_trans (hN₁ y hys n hn) (le_max_left N₁ N₂)
  let pairs : Finset (G × G) := (activeShifts p M ×ˢ activeShifts p M).filter fun x ↦ x.1 ≠ x.2
  obtain ⟨N, hN⟩ := hex pairs fun x hx ↦ (Finset.mem_filter.mp hx).2
  refine ⟨N + 1, fun m hm v hv w hw hvw ↦ ?_⟩
  dsimp only
  rw [Finset.disjoint_left]
  intro z hzv hzw
  rcases Finset.mem_add.mp hzv with ⟨y₁, hy₁, _, hsv, rfl⟩
  rcases Finset.mem_add.mp hzw with ⟨y₂, hy₂, _, hsw, hy_eq⟩
  rw [Finset.mem_singleton] at hsv hsw
  subst hsv hsw
  have hmem : p ^ m • (v - w) ∈ diff := by
    rw [nsmul_sub, Finset.mem_sub]
    refine ⟨y₂, hy₂, y₁, hy₁, ?_⟩
    rw [sub_eq_sub_iff_add_eq_add, add_comm (p ^ m • v) y₁]
    exact hy_eq
  have hpair : (v, w) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hw⟩, hvw⟩
  have hle : p ^ m ≤ N := hN (v, w) hpair (p ^ m) hmem
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpm : m < p ^ m := Nat.lt_pow_self hp2
  omega

/-- Explicit rectangular separation threshold on `ℤ × ℤ`: for any finite mask `M : Finset (ℤ × ℤ)`
and window `W` lying in a `w × h` lattice rectangle `[x₀, x₀ + w - 1] × [y₀, y₀ + h - 1]`,
`{W + {p ^ m • v} | v ∈ activeShifts p M}` is pairwise disjoint whenever `max w h ≤ p ^ m`. -/
theorem pairwiseDisjoint_translates_rect {p : ℕ} (M : Finset (ℤ × ℤ))
    (W : Finset (ℤ × ℤ)) {x₀ y₀ : ℤ} {w h : ℕ}
    (hW : ∀ q ∈ W, x₀ ≤ q.1 ∧ q.1 < x₀ + w ∧ y₀ ≤ q.2 ∧ q.2 < y₀ + h)
    {m : ℕ} (hm : max w h ≤ p ^ m) :
    (activeShifts p M : Set (ℤ × ℤ)).Pairwise fun v₁ v₂ ↦
      Disjoint (W + {p ^ m • v₁}) (W + {p ^ m • v₂}) := by
  intro v₁ _hv₁ v₂ _hv₂ hne
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases Finset.mem_add.mp hz₁ with ⟨q₁, hq₁, _, hs₁, rfl⟩
  rcases Finset.mem_add.mp hz₂ with ⟨q₂, hq₂, _, hs₂, hq_eq⟩
  rw [Finset.mem_singleton] at hs₁ hs₂
  subst hs₁ hs₂
  obtain ⟨hx₁₀, hx₁₁, hy₁₀, hy₁₁⟩ := hW q₁ hq₁
  obtain ⟨hx₂₀, hx₂₁, hy₂₀, hy₂₁⟩ := hW q₂ hq₂
  have hpm_nonneg : (0 : ℤ) ≤ (p : ℤ) ^ m := pow_nonneg (Int.natCast_nonneg p) m
  have hpm1 : (w : ℤ) ≤ (p : ℤ) ^ m := by
    exact_mod_cast le_trans (le_max_left w h) hm
  have hpm2 : (h : ℤ) ≤ (p : ℤ) ^ m := by
    exact_mod_cast le_trans (le_max_right w h) hm
  have hpair : q₁.1 + (p : ℤ) ^ m * v₁.1 = q₂.1 + (p : ℤ) ^ m * v₂.1 ∧
      q₁.2 + (p : ℤ) ^ m * v₁.2 = q₂.2 + (p : ℤ) ^ m * v₂.2 := by
    simpa [Prod.ext_iff, nsmul_eq_mul] using hq_eq.symm
  have hvne : v₁.1 ≠ v₂.1 ∨ v₁.2 ≠ v₂.2 := by
    by_contra hcon
    push Not at hcon
    exact hne (Prod.ext hcon.1 hcon.2)
  rcases hvne with hxne | hyne
  · rcases lt_or_gt_of_ne hxne with hlt | hgt
    · have hmul : (p : ℤ) ^ m ≤ (v₂.1 - v₁.1) * (p : ℤ) ^ m := by
        simpa using mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ v₂.1 - v₁.1) hpm_nonneg
      have hlin : (v₂.1 - v₁.1) * (p : ℤ) ^ m = q₁.1 - q₂.1 := by linear_combination -hpair.1
      omega
    · have hmul : (p : ℤ) ^ m ≤ (v₁.1 - v₂.1) * (p : ℤ) ^ m := by
        simpa using mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ v₁.1 - v₂.1) hpm_nonneg
      have hlin : (v₁.1 - v₂.1) * (p : ℤ) ^ m = q₂.1 - q₁.1 := by linear_combination hpair.1
      omega
  · rcases lt_or_gt_of_ne hyne with hlt | hgt
    · have hmul : (p : ℤ) ^ m ≤ (v₂.2 - v₁.2) * (p : ℤ) ^ m := by
        simpa using mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ v₂.2 - v₁.2) hpm_nonneg
      have hlin : (v₂.2 - v₁.2) * (p : ℤ) ^ m = q₁.2 - q₂.2 := by linear_combination -hpair.2
      omega
    · have hmul : (p : ℤ) ^ m ≤ (v₁.2 - v₂.2) * (p : ℤ) ^ m := by
        simpa using mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ v₁.2 - v₂.2) hpm_nonneg
      have hlin : (v₁.2 - v₂.2) * (p : ℤ) ^ m = q₂.2 - q₁.2 := by linear_combination hpair.2
      omega

end Separation

end PaperLib.Dynamics
