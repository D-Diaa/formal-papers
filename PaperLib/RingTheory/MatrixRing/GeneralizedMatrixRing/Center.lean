module

public import PaperLib.RingTheory.MatrixRing.GeneralizedMatrixRing.Basic
public import PaperLib.RingTheory.Morita.Context.MoritaOne
public import PaperLib.RingTheory.NonUnitalSubring.Basic
public import PaperLib.RingTheory.NonUnitalSubring.Idealizer

/-!
# Faithfulness, Centers, Connecting Isomorphisms, and Annihilators of Generalized Matrix Rings

This module develops the center and annihilator theory of faithful generalized matrix pairings
`PaperLib.Ring.GeneralizedMatrixPairing`:

1. Faithfulness (`PaperLib.Ring.GeneralizedMatrixPairing.IsFaithful`) requiring left/right
   faithfulness and absence of two-sidedly annihilated off-diagonal elements.
2. Automatic one-sided diagonal cancellation over nontrivial index types
   (`IsFaithful.eq_zero_of_mul_left_diag`, `IsFaithful.eq_zero_of_mul_right_diag`).
3. Characterization of `NonUnitalSubring.center P.MatrixRing` (`mem_center_iff`), diagonal center
   inclusions (`center_entry_mem_center`, `centerProj_le_center`), and the canonical connecting
   ring isomorphisms `PaperLib.Ring.GeneralizedMatrixPairing.tau` (`tau_mul_left`, `tau_unique`).
4. Triviality of total left and right annihilators (`leftAnnihilator_univ_eq_bot`,
   `rightAnnihilator_univ_eq_bot`).
5. Faithful and non-faithful witnesses: `M_ι(R)`, the non-unital matrix ring `M_ι(2ℤ)`, the
   asymmetric Morita pairing `twoIntMoritaPairing`, and the upper-triangular negative witness
   `upperTriangular2IntPairing`.

## Main definitions

- `PaperLib.Ring.GeneralizedMatrixPairing.IsFaithful`
- `PaperLib.Ring.GeneralizedMatrixPairing.centerDiagProjHom`,
  `PaperLib.Ring.GeneralizedMatrixPairing.centerProj`,
  `PaperLib.Ring.GeneralizedMatrixPairing.centerDiagProjEquiv`,
  `PaperLib.Ring.GeneralizedMatrixPairing.tau`
- `PaperLib.Ring.GeneralizedMatrixPairing.upperTriangular2IntPairing`

## Main results

- `PaperLib.Ring.GeneralizedMatrixPairing.IsFaithful.eq_zero_of_mul_left_diag`,
  `PaperLib.Ring.GeneralizedMatrixPairing.IsFaithful.eq_zero_of_mul_right_diag`
- `PaperLib.Ring.GeneralizedMatrixPairing.mem_center_iff`,
  `PaperLib.Ring.GeneralizedMatrixPairing.center_entry_mem_center`,
  `PaperLib.Ring.GeneralizedMatrixPairing.tau_mul_left`,
  `PaperLib.Ring.GeneralizedMatrixPairing.tau_unique`
- `PaperLib.Ring.GeneralizedMatrixPairing.eq_zero_of_mul_right_eq_zero`,
  `PaperLib.Ring.GeneralizedMatrixPairing.eq_zero_of_mul_left_eq_zero`,
  `PaperLib.Ring.GeneralizedMatrixPairing.leftAnnihilator_univ_eq_bot`,
  `PaperLib.Ring.GeneralizedMatrixPairing.rightAnnihilator_univ_eq_bot`
- `PaperLib.Ring.GeneralizedMatrixPairing.isFaithful_ofMatrix`,
  `PaperLib.Ring.GeneralizedMatrixPairing.isFaithful_ofMatrix_evenInt`,
  `PaperLib.Ring.GeneralizedMatrixPairing.isFaithful_ofMoritaPairing_twoIntMoritaPairing`,
  `PaperLib.Ring.GeneralizedMatrixPairing.centerProj_twoIntMoritaPairing_false`,
  `PaperLib.Ring.GeneralizedMatrixPairing.tau_twoIntMoritaPairing`,
  `PaperLib.Ring.GeneralizedMatrixPairing.not_isFaithful_upperTriangular2IntPairing`

## References

- P. Krylov and A. Tuganbaev, *Formal Matrices*, Springer, Cham, 2017,
  DOI `10.1007/978-3-319-53907-2`.
- T. Y. Lam, *Lectures on Modules and Rings*, Springer, New York, 1999,
  DOI `10.1007/978-1-4612-0525-8`.
- P. A. Krylov, *Isomorphism of generalized matrix rings*, Algebra and Logic 47 (2008), 258–262,
  DOI `10.1007/s10469-008-9016-y`.
- S. A. Amitsur, *Rings of quotients and Morita contexts*, J. Algebra 17 (1971), 273–298,
  DOI `10.1016/0021-8693(71)90034-2`.
-/

public section

namespace PaperLib.Ring

namespace GeneralizedMatrixPairing

/-! ### Faithfulness and automatic diagonal cancellation -/

section Faithfulness

variable {ι : Type*} {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)]

/-- Faithfulness conditions for a generalized matrix pairing `P`: each off-diagonal bimodule
`M i j` (`i ≠ j`) is left `M i i`-faithful, right `M j j`-faithful, and has no nonzero
element two-sidedly annihilated by `M i i` and `M j j`. -/
class IsFaithful (P : GeneralizedMatrixPairing ι M) : Prop where
  /-- Left faithfulness: `(∀ m : M i j, P.mul r m = 0) → r = 0` for `i ≠ j`. -/
  left_faithful : ∀ {i j : ι}, i ≠ j → ∀ r : M i i, (∀ m : M i j, P.mul r m = 0) → r = 0
  /-- Right faithfulness: `(∀ m : M i j, P.mul m s = 0) → s = 0` for `i ≠ j`. -/
  right_faithful : ∀ {i j : ι}, i ≠ j → ∀ s : M j j, (∀ m : M i j, P.mul m s = 0) → s = 0
  /-- Two-sided faithfulness: `(∀ a b, P.mul (P.mul a m) b = 0) → m = 0` for `i ≠ j`. -/
  bimodule_faithful : ∀ {i j : ι}, i ≠ j →
    ∀ m : M i j, (∀ (a : M i i) (b : M j j), P.mul (P.mul a m) b = 0) → m = 0

/-- Explicit characterization of `GeneralizedMatrixPairing.IsFaithful`. -/
theorem isFaithful_def (P : GeneralizedMatrixPairing ι M) :
    P.IsFaithful ↔
      (∀ {i j : ι}, i ≠ j → ∀ r : M i i, (∀ m : M i j, P.mul r m = 0) → r = 0) ∧
        (∀ {i j : ι}, i ≠ j → ∀ s : M j j, (∀ m : M i j, P.mul m s = 0) → s = 0) ∧
          (∀ {i j : ι}, i ≠ j →
            ∀ m : M i j, (∀ (a : M i i) (b : M j j), P.mul (P.mul a m) b = 0) → m = 0) :=
  ⟨fun h ↦ ⟨h.left_faithful, h.right_faithful, h.bimodule_faithful⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- In a faithful pairing, any `m : M i j` (`i ≠ j`) annihilated on the left by `M i i`
vanishes. -/
theorem IsFaithful.eq_zero_of_mul_diag_left (P : GeneralizedMatrixPairing ι M) [hP : P.IsFaithful]
    {i j : ι} (hij : i ≠ j) (m : M i j) (hm : ∀ a : M i i, P.mul a m = 0) : m = 0 :=
  hP.bimodule_faithful hij m fun a b ↦ by rw [hm a, P.zero_mul]

/-- In a faithful pairing, any `m : M i j` (`i ≠ j`) annihilated on the right by `M j j`
vanishes. -/
theorem IsFaithful.eq_zero_of_mul_diag_right (P : GeneralizedMatrixPairing ι M) [hP : P.IsFaithful]
    {i j : ι} (hij : i ≠ j) (m : M i j) (hm : ∀ b : M j j, P.mul m b = 0) : m = 0 :=
  hP.bimodule_faithful hij m fun a b ↦ by rw [P.mul_assoc, hm b, P.mul_zero]

/-- Automatic left diagonal cancellation: over a nontrivial index type `ι` (`|ι| ≥ 2`), if
`r * a = 0` for all `r : M k k`, then `a = 0`. -/
theorem IsFaithful.eq_zero_of_mul_left_diag (P : GeneralizedMatrixPairing ι M) [hP : P.IsFaithful]
    [Nontrivial ι] {k : ι} (a : M k k) (ha : ∀ r : M k k, r * a = 0) : a = 0 := by
  obtain ⟨j, hj⟩ := exists_ne k
  refine hP.left_faithful hj.symm a fun m ↦
    IsFaithful.eq_zero_of_mul_diag_left P hj.symm (P.mul a m) fun r ↦ ?_
  rw [← P.mul_assoc, P.mul_diag, ha r, P.zero_mul]

/-- Automatic right diagonal cancellation: over a nontrivial index type `ι` (`|ι| ≥ 2`), if
`b * r = 0` for all `r : M k k`, then `b = 0`. -/
theorem IsFaithful.eq_zero_of_mul_right_diag (P : GeneralizedMatrixPairing ι M) [hP : P.IsFaithful]
    [Nontrivial ι] {k : ι} (b : M k k) (hb : ∀ r : M k k, b * r = 0) : b = 0 := by
  obtain ⟨i, hi⟩ := exists_ne k
  refine hP.right_faithful hi b fun m ↦
    IsFaithful.eq_zero_of_mul_diag_right P hi (P.mul m b) fun r ↦ ?_
  rw [P.mul_assoc, P.mul_diag, hb r, P.mul_zero]

end Faithfulness

/-! ### Center description and connecting isomorphisms -/

section CenterTheory

variable {ι : Type*} {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)]
  (P : GeneralizedMatrixPairing ι M)

private lemma center_entry_eq_zero_of_ne [Fintype ι] [P.IsFaithful]
    {z : P.MatrixRing} (hz : z ∈ NonUnitalSubring.center P.MatrixRing)
    {i j : ι} (hij : i ≠ j) : z.entry i j = 0 := by
  classical
  refine IsFaithful.eq_zero_of_mul_diag_left P hij (z.entry i j) fun a ↦ ?_
  have hcomm := (NonUnitalSubring.mem_center_iff.mp hz) (P.single i i a)
  have h := congr_arg (fun w : P.MatrixRing ↦ w.entry i j) hcomm
  rwa [P.single_mul_entry_same, P.mul_single_entry_of_ne _ _ hij] at h

private lemma center_diag_mul_eq_mul_diag [Fintype ι]
    {z : P.MatrixRing} (hz : z ∈ NonUnitalSubring.center P.MatrixRing)
    {i j : ι} (m : M i j) :
    P.mul (z.entry i i) m = P.mul m (z.entry j j) := by
  classical
  have hcomm := (NonUnitalSubring.mem_center_iff.mp hz) (P.single i j m)
  have h := congr_arg (fun w : P.MatrixRing ↦ w.entry i j) hcomm
  rw [P.mul_single_entry_same, P.single_mul_entry_same] at h
  exact h.symm

/-- Every central element `z` of a faithful generalized matrix ring over `[Nontrivial ι]` has
central diagonal entries `z.entry i i` in `M i i` (commutation form). -/
theorem center_entry_mul_comm [Fintype ι] [Nontrivial ι] [hP : P.IsFaithful]
    {z : P.MatrixRing} (hz : z ∈ NonUnitalSubring.center P.MatrixRing) (i : ι) (r : M i i) :
    r * z.entry i i = z.entry i i * r := by
  obtain ⟨j, hj⟩ := exists_ne i
  symm
  rw [← sub_eq_zero]
  refine hP.left_faithful hj.symm (z.entry i i * r - r * z.entry i i) fun m ↦ ?_
  rw [P.sub_mul, ← P.mul_diag, ← P.mul_diag, P.mul_assoc, P.mul_assoc,
    center_diag_mul_eq_mul_diag P hz m, center_diag_mul_eq_mul_diag P hz (P.mul r m),
    ← P.mul_assoc, sub_self]

/-- Characterization of the center of `P.MatrixRing` for a faithful pairing over `[Nontrivial ι]`:
`z ∈ center P.MatrixRing` iff `z` is diagonal and `z_{ii} ∘ m = m ∘ z_{jj}` for all `i ≠ j`
and `m : M i j`. -/
theorem mem_center_iff [Fintype ι] [Nontrivial ι] [hP : P.IsFaithful] {z : P.MatrixRing} :
    z ∈ NonUnitalSubring.center P.MatrixRing ↔
      (∀ i j : ι, i ≠ j → z.entry i j = 0) ∧
        ∀ {i j : ι}, i ≠ j → ∀ m : M i j, P.mul (z.entry i i) m = P.mul m (z.entry j j) := by
  refine ⟨fun hz ↦ ?_, fun ⟨hdiag, hrel⟩ ↦ ?_⟩
  · exact ⟨fun _ _ hij ↦ center_entry_eq_zero_of_ne P hz hij,
      fun _ m ↦ center_diag_mul_eq_mul_diag P hz m⟩
  · have hcent : ∀ i : ι, ∀ a : M i i, a * z.entry i i = z.entry i i * a := fun i a ↦ by
      obtain ⟨j, hj⟩ := exists_ne i
      symm
      rw [← sub_eq_zero]
      refine hP.left_faithful hj.symm (z.entry i i * a - a * z.entry i i) fun m ↦ ?_
      rw [P.sub_mul, ← P.mul_diag, ← P.mul_diag, P.mul_assoc, P.mul_assoc,
        hrel hj.symm m, hrel hj.symm (P.mul a m), ← P.mul_assoc, sub_self]
    rw [NonUnitalSubring.mem_center_iff]
    intro x
    ext p q
    rw [GeneralizedMatrixPairing.MatrixRing.mul_entry,
      GeneralizedMatrixPairing.MatrixRing.mul_entry]
    have hL : ∑ k : ι, P.mul (x.entry p k) (z.entry k q) = P.mul (x.entry p q) (z.entry q q) := by
      refine Finset.sum_eq_single q (fun k _ hk ↦ ?_) fun hq ↦ (hq (Finset.mem_univ q)).elim
      rw [hdiag k q hk, P.mul_zero]
    have hR : ∑ k : ι, P.mul (z.entry p k) (x.entry k q) = P.mul (z.entry p p) (x.entry p q) := by
      refine Finset.sum_eq_single p (fun k _ hk ↦ ?_) fun hp ↦ (hp (Finset.mem_univ p)).elim
      rw [hdiag p k hk.symm, P.zero_mul]
    rw [hL, hR]
    by_cases hpq : p = q
    · subst hpq; rw [P.mul_diag, P.mul_diag, hcent p (x.entry p p)]
    · exact (hrel hpq (x.entry p q)).symm

/-- Every central element `z` of `P.MatrixRing` has `z.entry i i ∈ NonUnitalSubring.center (M i i)`
with respect to `P.diagNonUnitalRing i`. -/
theorem center_entry_mem_center [Fintype ι] [Nontrivial ι] [P.IsFaithful]
    {z : P.MatrixRing} (hz : z ∈ NonUnitalSubring.center P.MatrixRing) (i : ι) :
    let _ := P.diagNonUnitalRing i
    z.entry i i ∈ NonUnitalSubring.center (M i i) :=
  let _ := P.diagNonUnitalRing i
  NonUnitalSubring.mem_center_iff.mpr fun r ↦ P.center_entry_mul_comm hz i r

/-- Diagonal projection of the center `NonUnitalSubring.center P.MatrixRing →ₙ+* M i i`
as a non-unital ring homomorphism into `(M i i, P.diagNonUnitalRing i)`. -/
def centerDiagProjHom [Fintype ι] [P.IsFaithful] (i : ι) :
    let _ := P.diagNonUnitalRing i
    NonUnitalSubring.center P.MatrixRing →ₙ+* M i i :=
  let _ := P.diagNonUnitalRing i
  { toFun := fun z ↦ z.1.entry i i
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl
    map_mul' := fun z w ↦ by
      change (z.1 * w.1).entry i i = z.1.entry i i * w.1.entry i i
      rw [GeneralizedMatrixPairing.MatrixRing.mul_entry, Finset.sum_eq_single i]
      · exact P.mul_diag _ _
      · intro k _ hk
        rw [center_entry_eq_zero_of_ne P z.2 hk.symm, P.zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim }

/-- Evaluating `P.centerDiagProjHom i z` returns `z.1.entry i i`. -/
@[simp, grind =] theorem centerDiagProjHom_apply [Fintype ι] [P.IsFaithful] (i : ι)
    (z : NonUnitalSubring.center P.MatrixRing) :
    P.centerDiagProjHom i z = z.1.entry i i := by rfl

/-- In a faithful pairing, each diagonal projection `P.centerDiagProjHom i` is injective on
`NonUnitalSubring.center P.MatrixRing`. -/
theorem centerDiagProjHom_injective [Fintype ι] [hP : P.IsFaithful] (i : ι) :
    Function.Injective (P.centerDiagProjHom i) := by
  let _ := P.diagNonUnitalRing i
  refine (injective_iff_map_eq_zero (P.centerDiagProjHom i)).mpr fun z hz ↦ ?_
  have hz_eq : z.1.entry i i = 0 := hz
  ext p q
  by_cases hpq : p = q
  · subst hpq
    by_cases hpi : p = i
    · subst hpi; exact hz_eq
    · refine hP.right_faithful (Ne.symm hpi) (z.1.entry p p) fun m ↦ ?_
      rw [← center_diag_mul_eq_mul_diag P z.2 m, hz_eq, P.zero_mul]
  · exact center_entry_eq_zero_of_ne P z.2 hpq

/-- Image `π_i(Z(G(P)))` of the center of `P.MatrixRing` inside `M i i` as a non-unital
subring with respect to `P.diagNonUnitalRing i`. -/
def centerProj [Fintype ι] [P.IsFaithful] (i : ι) :
    let _ := P.diagNonUnitalRing i
    NonUnitalSubring (M i i) :=
  let _ := P.diagNonUnitalRing i
  (P.centerDiagProjHom i).range

/-- Characterization of membership in `P.centerProj i`. -/
@[grind =] theorem mem_centerProj_iff [Fintype ι] [P.IsFaithful] (i : ι)
    {r : M i i} :
    (let _ := P.diagNonUnitalRing i; r ∈ P.centerProj i) ↔
      ∃ z ∈ NonUnitalSubring.center P.MatrixRing, z.entry i i = r := by
  let _ := P.diagNonUnitalRing i
  change r ∈ (P.centerDiagProjHom i).range ↔ _
  rw [NonUnitalRingHom.mem_range]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, hz⟩, fun ⟨z, hz, hzr⟩ ↦ ⟨⟨z, hz⟩, hzr⟩⟩

/-- Every projected central subring `P.centerProj i` is contained in
`NonUnitalSubring.center (M i i)`. -/
theorem centerProj_le_center [Fintype ι] [Nontrivial ι] [P.IsFaithful] (i : ι) :
    let _ := P.diagNonUnitalRing i
    P.centerProj i ≤ NonUnitalSubring.center (M i i) :=
  let _ := P.diagNonUnitalRing i
  fun _ hr ↦
    let ⟨_, hz, hzr⟩ := (P.mem_centerProj_iff i).mp hr
    hzr ▸ P.center_entry_mem_center hz i

/-- Ring isomorphism between `NonUnitalSubring.center P.MatrixRing` and `P.centerProj i`. -/
noncomputable def centerDiagProjEquiv [Fintype ι] [P.IsFaithful] (i : ι) :
    NonUnitalSubring.center P.MatrixRing ≃+* P.centerProj i :=
  let _ := P.diagNonUnitalRing i
  RingEquiv.ofBijective
    (NonUnitalRingHom.codRestrict (P.centerDiagProjHom i) (P.centerProj i) fun z ↦
      NonUnitalRingHom.mem_range_self _ z)
    ⟨fun _ _ h ↦ P.centerDiagProjHom_injective i (congr_arg Subtype.val h),
      fun r ↦ by
        obtain ⟨z, hz⟩ := r.2
        exact ⟨z, Subtype.ext hz⟩⟩

/-- Coercing `P.centerDiagProjEquiv i z` into `M i i` gives `z.1.entry i i`. -/
@[simp, grind =] theorem coe_centerDiagProjEquiv_apply [Fintype ι] [P.IsFaithful] (i : ι)
    (z : NonUnitalSubring.center P.MatrixRing) :
    (P.centerDiagProjEquiv i z : M i i) = z.1.entry i i := by rfl

/-- The `(i, i)`-entry of `(P.centerDiagProjEquiv i).symm r` equals `(r : M i i)`. -/
@[simp] theorem entry_centerDiagProjEquiv_symm_self [Fintype ι] [P.IsFaithful] (i : ι)
    (r : P.centerProj i) :
    (((P.centerDiagProjEquiv i).symm r : NonUnitalSubring.center P.MatrixRing).1).entry i i =
      (r : M i i) :=
  congr_arg Subtype.val ((P.centerDiagProjEquiv i).apply_symm_apply r)

/-- Canonical connecting ring isomorphism `τ_i^j : P.centerProj i ≃+* P.centerProj j`
determined by `r ∘ m = m ∘ τ_i^j(r)` for all `m : M i j`. -/
noncomputable def tau [Fintype ι] [P.IsFaithful] (i j : ι) :
    P.centerProj i ≃+* P.centerProj j :=
  (P.centerDiagProjEquiv i).symm.trans (P.centerDiagProjEquiv j)

/-- Unfolding equation for `P.tau i j`. -/
theorem tau_def [Fintype ι] [P.IsFaithful] (i j : ι) :
    P.tau i j = (P.centerDiagProjEquiv i).symm.trans (P.centerDiagProjEquiv j) := by rfl

/-- Intertwining property of `P.tau i j`: for `i ≠ j`, `r : P.centerProj i`, and `m : M i j`,
`P.mul (r : M i i) m = P.mul m (P.tau i j r : M j j)`. -/
theorem tau_mul_left [Fintype ι] [P.IsFaithful] {i j : ι} (_hij : i ≠ j)
    (r : P.centerProj i) (m : M i j) :
    P.mul (r : M i i) m = P.mul m (P.tau i j r : M j j) := by
  let z := (P.centerDiagProjEquiv i).symm r
  have h := center_diag_mul_eq_mul_diag P z.2 m
  simpa [z, tau_def] using h

/-- Uniqueness of the connecting map `P.tau i j`: any map `f : P.centerProj i → P.centerProj j`
satisfying `P.mul r m = P.mul m (f r)` for all `m : M i j` (`i ≠ j`) equals `P.tau i j`. -/
theorem tau_unique [Fintype ι] [hP : P.IsFaithful] {i j : ι} (hij : i ≠ j)
    (f : P.centerProj i → P.centerProj j)
    (hf : ∀ (r : P.centerProj i) (m : M i j), P.mul (r : M i i) m = P.mul m (f r : M j j)) :
    f = P.tau i j := by
  funext r
  apply Subtype.ext
  rw [← sub_eq_zero]
  refine hP.right_faithful hij ((f r : M j j) - (P.tau i j r : M j j)) fun m ↦ ?_
  rw [P.mul_sub, ← hf r m, ← P.tau_mul_left hij r m, sub_self]

end CenterTheory

/-! ### Triviality of total annihilators -/

section Annihilators

variable {ι : Type*} {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)]
  (P : GeneralizedMatrixPairing ι M) [Fintype ι] [Nontrivial ι] [P.IsFaithful]

/-- In a faithful generalized matrix ring over `[Nontrivial ι]`, if `u * x = 0` for every
`x : P.MatrixRing`, then `u = 0`. -/
theorem eq_zero_of_mul_right_eq_zero (u : P.MatrixRing) (hu : ∀ x : P.MatrixRing, u * x = 0) :
    u = 0 := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    refine IsFaithful.eq_zero_of_mul_right_diag P (u.entry i i) fun r ↦ ?_
    have h := congr_arg (fun w : P.MatrixRing ↦ w.entry i i) (hu (P.single i i r))
    simpa [P.mul_single_entry_same, P.mul_diag] using h
  · refine IsFaithful.eq_zero_of_mul_diag_right P hij (u.entry i j) fun b ↦ ?_
    have h := congr_arg (fun w : P.MatrixRing ↦ w.entry i j) (hu (P.single j j b))
    simpa [P.mul_single_entry_same] using h

/-- In a faithful generalized matrix ring over `[Nontrivial ι]`, if `x * u = 0` for every
`x : P.MatrixRing`, then `u = 0`. -/
theorem eq_zero_of_mul_left_eq_zero (u : P.MatrixRing) (hu : ∀ x : P.MatrixRing, x * u = 0) :
    u = 0 := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    refine IsFaithful.eq_zero_of_mul_left_diag P (u.entry i i) fun r ↦ ?_
    have h := congr_arg (fun w : P.MatrixRing ↦ w.entry i i) (hu (P.single i i r))
    simpa [P.single_mul_entry_same, P.mul_diag] using h
  · refine IsFaithful.eq_zero_of_mul_diag_left P hij (u.entry i j) fun a ↦ ?_
    have h := congr_arg (fun w : P.MatrixRing ↦ w.entry i j) (hu (P.single i i a))
    simpa [P.single_mul_entry_same] using h

/-- The total left annihilator of `P.MatrixRing` is trivial (`⊥`). -/
theorem leftAnnihilator_univ_eq_bot :
    NonUnitalSubring.leftAnnihilator (Set.univ : Set P.MatrixRing) = ⊥ :=
  eq_bot_iff.mpr fun u hu ↦ NonUnitalSubring.mem_bot.mpr <|
    P.eq_zero_of_mul_right_eq_zero u fun x ↦
      NonUnitalSubring.mem_leftAnnihilator_iff.mp hu x (Set.mem_univ x)

/-- The total right annihilator of `P.MatrixRing` is trivial (`⊥`). -/
theorem rightAnnihilator_univ_eq_bot :
    NonUnitalSubring.rightAnnihilator (Set.univ : Set P.MatrixRing) = ⊥ :=
  eq_bot_iff.mpr fun u hu ↦ NonUnitalSubring.mem_bot.mpr <|
    P.eq_zero_of_mul_left_eq_zero u fun x ↦
      NonUnitalSubring.mem_rightAnnihilator_iff.mp hu x (Set.mem_univ x)

end Annihilators

/-! ### Concrete faithful, non-unital, asymmetric, and negative witnesses -/

section Witnesses

/-- Every unital ring `R` yields a faithful matrix pairing `ofMatrix ι R`. -/
instance isFaithful_ofMatrix (ι R : Type*) [Ring R] : (ofMatrix ι R).IsFaithful where
  left_faithful _ r hr := by simpa using hr (1 : R)
  right_faithful _ s hs := by simpa using hs (1 : R)
  bimodule_faithful _ m hm := by simpa using hm (1 : R) (1 : R)

/-- Non-unital faithful witness: `ofMatrix ι NonUnitalSubring.evenInt` is faithful despite `2ℤ`
having no multiplicative identity. -/
instance isFaithful_ofMatrix_evenInt (ι : Type*) :
    (ofMatrix ι NonUnitalSubring.evenInt).IsFaithful where
  left_faithful _ r hr := by
    have h2 : (r : ℤ) * 2 = 0 := congr_arg Subtype.val (hr ⟨2, NonUnitalSubring.two_mem_evenInt⟩)
    exact Subtype.ext (mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2)
  right_faithful _ s hs := by
    have h2 : 2 * (s : ℤ) = 0 := congr_arg Subtype.val (hs ⟨2, NonUnitalSubring.two_mem_evenInt⟩)
    exact Subtype.ext (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2)
  bimodule_faithful _ m hm := by
    have h := congr_arg Subtype.val
      (hm ⟨2, NonUnitalSubring.two_mem_evenInt⟩ ⟨2, NonUnitalSubring.two_mem_evenInt⟩)
    change 2 * (m : ℤ) * 2 = 0 at h
    exact Subtype.ext (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      (mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by simpa using h)))

section MoritaWitness

open scoped Algebra.MoritaPairing

private def twoIntDiag (k : ℤ) :
    ∀ i : Bool, MoritaBlock ℤ ℤ ↥Algebra.MoritaPairing.twoIntIdeal ℤ i i
  | false => k
  | true => k

/-- Asymmetric non-strict Morita witness: `ofMoritaPairing twoIntMoritaPairing` is faithful. -/
instance isFaithful_ofMoritaPairing_twoIntMoritaPairing :
    (ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).IsFaithful where
  left_faithful {i j} hij r hr := by
    rcases i with ⟨⟩ <;> rcases j with ⟨⟩
    · exact absurd rfl hij
    · let r' : ℤ := r
      have h2 := congr_arg Subtype.val (hr ⟨2, Ideal.mem_span_singleton_self 2⟩)
      change r' * 2 = 0 at h2
      exact mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2
    · let r' : ℤ := r
      have h1 := hr (1 : ℤ)
      change r' * (1 : ℤ) = 0 at h1
      simpa using h1
    · exact absurd rfl hij
  right_faithful {i j} hij s hs := by
    rcases i with ⟨⟩ <;> rcases j with ⟨⟩
    · exact absurd rfl hij
    · let s' : ℤ := s
      have h2 := congr_arg Subtype.val (hs ⟨2, Ideal.mem_span_singleton_self 2⟩)
      change (2 : ℤ) * s' = 0 at h2
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2
    · let s' : ℤ := s
      have h1 := hs (1 : ℤ)
      change (1 : ℤ) * s' = 0 at h1
      simpa using h1
    · exact absurd rfl hij
  bimodule_faithful {i j} hij m hm := by
    rcases i with ⟨⟩ <;> rcases j with ⟨⟩
    · exact absurd rfl hij
    · let m' : ↥Algebra.MoritaPairing.twoIntIdeal := m
      have h1 := congr_arg Subtype.val (hm (1 : ℤ) (1 : ℤ))
      change (1 : ℤ) * (m' : ℤ) * (1 : ℤ) = 0 at h1
      exact Subtype.ext (by simpa using h1)
    · let m' : ℤ := m
      have h1 := hm (1 : ℤ) (1 : ℤ)
      change (1 : ℤ) * m' * (1 : ℤ) = 0 at h1
      simpa using h1
    · exact absurd rfl hij

private lemma twoInt_scalar_mem_center (k : ℤ) :
    (ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).diag (twoIntDiag k) ∈
      NonUnitalSubring.center
        (ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).MatrixRing := by
  rw [(ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).mem_center_iff]
  refine ⟨fun i j hij ↦ diag_entry_of_ne _ _ hij, fun {i j} hij m ↦ ?_⟩
  rcases i with ⟨⟩ <;> rcases j with ⟨⟩
  · exact absurd rfl hij
  · apply Subtype.ext
    simp only [diag_entry_same, twoIntDiag]
    change k * (m : ℤ) = (m : ℤ) * k
    exact mul_comm k (m : ℤ)
  · simp only [diag_entry_same, twoIntDiag]
    change k * (m : ℤ) = (m : ℤ) * k
    exact mul_comm k (m : ℤ)
  · exact absurd rfl hij

/-- In `ofMoritaPairing twoIntMoritaPairing`, the `(false, false)` center projection equals `⊤`. -/
theorem centerProj_twoIntMoritaPairing_false :
    (ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).centerProj false = ⊤ := by
  rw [NonUnitalSubring.eq_top_iff']
  intro k
  rw [mem_centerProj_iff]
  exact ⟨(ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).diag (twoIntDiag k),
    twoInt_scalar_mem_center k,
    (ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).diag_entry_same _ false⟩

/-- In `ofMoritaPairing twoIntMoritaPairing`, the `(true, true)` center projection equals `⊤`. -/
theorem centerProj_twoIntMoritaPairing_true :
    (ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).centerProj true = ⊤ := by
  rw [NonUnitalSubring.eq_top_iff']
  intro k
  rw [mem_centerProj_iff]
  exact ⟨(ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).diag (twoIntDiag k),
    twoInt_scalar_mem_center k,
    (ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).diag_entry_same _ true⟩

/-- The connecting isomorphism `τ_{false}^{true}` for `twoIntMoritaPairing` acts as the
identity on `ℤ`. -/
theorem tau_twoIntMoritaPairing
    (r : (ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).centerProj false) :
    ((ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).tau false true r : ℤ) =
      (r : ℤ) := by
  have h := congr_arg Subtype.val <|
    (ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).tau_mul_left
      (by decide : false ≠ true) r ⟨2, Ideal.mem_span_singleton_self 2⟩
  change (r : ℤ) * 2 =
    2 * ((ofMoritaPairing Algebra.MoritaPairing.twoIntMoritaPairing).tau false true r : ℤ) at h
  linarith

end MoritaWitness

section NegativeWitness

/-- Block family for the `2 × 2` upper-triangular integer matrix ring `T_2(ℤ)` indexed by
`Bool × Bool`, with zero `(true, false)` block. -/
@[expose, reducible] def UpperTriangular2IntBlock : Bool → Bool → Type
  | false, false => ℤ
  | false, true => ℤ
  | true, false => (⊥ : AddSubgroup ℤ)
  | true, true => ℤ

/-- Additive abelian group structure on each block of `UpperTriangular2IntBlock`. -/
instance instAddCommGroupUpperTriangular2IntBlock :
    (i j : Bool) → AddCommGroup (UpperTriangular2IntBlock i j)
  | false, false => inferInstance
  | false, true => inferInstance
  | true, false => inferInstance
  | true, true => inferInstance

/-- Multiplication on each diagonal block of `UpperTriangular2IntBlock`. -/
instance instMulUpperTriangular2IntBlockDiag :
    (i : Bool) → Mul (UpperTriangular2IntBlock i i)
  | false => inferInstance
  | true => inferInstance

/-- Block multiplication for `T_2(ℤ)`. -/
def upperTriangular2IntMul :
    ∀ {i j k : Bool},
      UpperTriangular2IntBlock i j → UpperTriangular2IntBlock j k → UpperTriangular2IntBlock i k
  | false, false, false => fun (a b : ℤ) ↦ a * b
  | false, false, true => fun (a b : ℤ) ↦ a * b
  | false, true, false => fun _ _ ↦ 0
  | false, true, true => fun (a b : ℤ) ↦ a * b
  | true, false, false => fun _ _ ↦ 0
  | true, false, true => fun _ _ ↦ 0
  | true, true, false => fun _ _ ↦ 0
  | true, true, true => fun (a b : ℤ) ↦ a * b

/-- Generalized matrix pairing realizing the `2 × 2` upper-triangular integer ring `T_2(ℤ)`. -/
def upperTriangular2IntPairing : GeneralizedMatrixPairing Bool UpperTriangular2IntBlock where
  mul := upperTriangular2IntMul
  mul_diag := by rintro ⟨⟩ a b <;> rfl
  add_mul := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩ a₁ a₂ b <;> dsimp only [upperTriangular2IntMul] <;> simp [_root_.add_mul]
  mul_add := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩ a b₁ b₂ <;> dsimp only [upperTriangular2IntMul] <;> simp [_root_.mul_add]
  mul_assoc := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ a b c <;> dsimp only [upperTriangular2IntMul] <;> simp [_root_.mul_assoc]

/-- Negative faithfulness witness: `T_2(ℤ)` fails `GeneralizedMatrixPairing.IsFaithful`
because `1 : ℤ` annihilates the zero `(true, false)` block on the left. -/
theorem not_isFaithful_upperTriangular2IntPairing :
    ¬ upperTriangular2IntPairing.IsFaithful := by
  intro h
  have h1 := h.left_faithful (by decide : true ≠ false) (1 : ℤ) fun _ ↦ Subsingleton.elim _ _
  exact one_ne_zero h1

end NegativeWitness

end Witnesses

end GeneralizedMatrixPairing

end PaperLib.Ring
