module

public import PaperLib.Probability.ContactProcessPhaseTransition.StrongCritFinite
public import PaperLib.Probability.ContactProcessPhaseTransition.TreeDrift

/-!
# Strict Separation of Critical Rates and Two-Phase Transition on Regular Trees

This module completes the proof of the Pemantle–Liggett–Stacey–Zhang (1992, 1996) two-phase
transition theorem on the $d$-regular tree $\mathbb{T}^d$ ($d \ge 3$).

For branching number $k = d - 1 \in \{2, 3, 4, 5\}$, strict separation
$\lambda_c^{(1)}(\mathbb{T}^{k+1}) < \lambda_c^{(2)}(\mathbb{T}^{k+1})$ is proved via finite
horocycle-local Lyapunov/supermartingale certificates (`horWeight`) combined with a directed-edge
flux telescoping identity over the horocycle tree and verified in the pure Lean kernel
(`by decide`). Combined with the elementary separation for $k \ge 6$ (`TreeDrift`),
strong-critical-rate finiteness (`StrongCritFinite`), critical global extinction
(`TreeCriticalExtinction`), critical local extinction (`TreeLocalSurvival`), and supercritical
conditional local survival (`TreeLocalSurvival`), this establishes all five parts of the theorem.

## Main declarations
* `ProbabilityTheory.contactCritRate_lt_contactStrongCritRate_regularTreeBranchGraph`: strict
  separation $\lambda_c^{(1)}(\mathbb{T}^{k+1}, o) < \lambda_c^{(2)}(\mathbb{T}^{k+1}, o)$ for
  all $k \ge 2$.
* `ProbabilityTheory.pemantleLiggettStaceyZhang_regularTree_twoPhaseTransitions_proof`: complete
  proof under standard Lean axioms of all five clauses of the Pemantle–Liggett–Stacey–Zhang
  theorem on $\mathbb{T}^d$
  ($d \ge 3$).
-/

open SimpleGraph MeasureTheory

namespace ProbabilityTheory

/-! ### Computable horocycle certificate verifier -/

section CertificateChecker

private def horIdx (k : ℕ) (a p : Bool) (c : ℕ) : ℕ :=
  ((if a then 2 else 0) + (if p then 1 else 0)) * (k + 1) + c

private def allBool (p : Bool → Bool) : Bool :=
  p false && p true

private def allNat : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allNat n p

private lemma allBool_eq_true_iff {p : Bool → Bool} :
    allBool p = true ↔ ∀ b : Bool, p b = true := by
  simp only [allBool, Bool.and_eq_true]
  constructor
  · rintro ⟨hf, ht⟩ (_ | _) <;> assumption
  · intro h; exact ⟨h false, h true⟩

private lemma allNat_eq_true_iff {n : ℕ} {p : ℕ → Bool} :
    allNat n p = true ↔ ∀ m < n, p m = true := by
  induction n with
  | zero => simp [allNat]
  | succ m ih =>
    simp only [allNat, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hm, hlt⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
      · exact hlt j h1
      · exact hm
    · intro h
      exact ⟨h m (Nat.lt_succ_self m), fun j hj ↦ h j (Nat.lt_succ_of_lt hj)⟩

private lemma getD_nonneg_of_all {l : List ℤ}
    (h : l.all (fun x ↦ decide (0 ≤ x)) = true) (i : ℕ) : 0 ≤ l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ j => simpa using ih h.2 j

private lemma natAbs_getD_le_sum (l : List ℤ) (i : ℕ) :
    (l.getD i 0).natAbs ≤ (l.map Int.natAbs).sum := by
  induction l generalizing i with
  | nil => simp
  | cons a tl ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
      exact (ih j).trans (Nat.le_add_left _ _)

private lemma abs_getD_le_sum_natAbs (l : List ℤ) (i : ℕ) :
    |(l.getD i 0 : ℝ)| ≤ ((l.map Int.natAbs).sum : ℝ) := by
  have h1 : |(l.getD i 0 : ℝ)| = ((l.getD i 0).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h1]
  exact_mod_cast natAbs_getD_le_sum l i

private def horCellLhs (k : ℕ) (lN lD rhoN rhoD dD : ℤ) (phi u1 u0 : List ℤ)
    (az pz : Bool) (cz : ℕ) (py : Bool) (cy : ℕ) : ℤ :=
  let ay := pz
  let sz := horIdx k az pz cz
  let sy := horIdx k ay py cy
  let lD_loc :=
    if az then lD * (phi.getD (horIdx k false pz cz) 0 - phi.getD sz 0)
    else lN * ((if pz then 1 else 0) + (cz : ℤ)) *
      (phi.getD (horIdx k true pz cz) 0 - phi.getD sz 0)
  let lD_par :=
    lD * ((cz : ℤ) * u1.getD sz 0 + ((k - cz : ℕ) : ℤ) * u0.getD sz 0)
  let lD_cr_p :=
    if az then lD * (phi.getD (horIdx k ay py (cy - 1)) 0 - phi.getD sy 0)
    else lN * ((if ay then 1 else 0) + (cz : ℤ)) *
      (phi.getD (horIdx k ay py (cy + 1)) 0 - phi.getD sy 0)
  let lD_cr_c :=
    if ay then lD * (phi.getD (horIdx k az false cz) 0 - phi.getD sz 0)
    else lN * ((if py then 1 else 0) + (cy : ℤ)) *
      (phi.getD (horIdx k az true cz) 0 - phi.getD sz 0)
  let uy := if az then u1.getD sy 0 else u0.getD sy 0
  dD * (rhoN * (lD_loc + lD_par + lD_cr_c) + rhoD * (lD_cr_p - lD * uy))

private def horCellOK (k : ℕ) (isUpper : Bool) (lN lD rhoN rhoD dN dD D : ℤ)
    (phi u1 u0 : List ℤ) (az pz : Bool) (cz : ℕ) (py : Bool) (cy : ℕ) : Bool :=
  if (az && cy == 0) || (!az && cy == k) then true
  else
    let lhs := horCellLhs k lN lD rhoN rhoD dD phi u1 u0 az pz cz py cy
    let sz := horIdx k az pz cz
    if isUpper then decide (lhs ≤ -dN * lD * rhoN * phi.getD sz 0)
    else decide (dN * lD * rhoN * (if az then D else 0) ≤ lhs)

private def checkHorCert (k : ℕ) (isUpper : Bool) (lN lD rhoN rhoD dN dD D : ℤ)
    (phi u1 u0 : List ℤ) : Bool :=
  decide (phi.getD 0 0 = 0) &&
  decide (u1.getD 0 0 = 0) &&
  decide (u0.getD 0 0 = 0) &&
  phi.all (fun x ↦ decide (0 ≤ x)) &&
  (if isUpper then
    allBool fun pz ↦ allNat (k + 1) fun cz ↦ decide (D ≤ phi.getD (horIdx k true pz cz) 0)
  else
    decide (D ≤ phi.getD (horIdx k true false 0) 0)) &&
  allBool fun az ↦ allBool fun pz ↦ allNat (k + 1) fun cz ↦
    allBool fun py ↦ allNat (k + 1) fun cy ↦
      horCellOK k isUpper lN lD rhoN rhoD dN dD D phi u1 u0 az pz cz py cy

private lemma checkHorCert_upper_spec {k : ℕ} {lN lD rhoN rhoD dN dD D : ℤ}
    {phi u1 u0 : List ℤ}
    (h : checkHorCert k true lN lD rhoN rhoD dN dD D phi u1 u0 = true) :
    phi.getD 0 0 = 0 ∧
    u1.getD 0 0 = 0 ∧
    u0.getD 0 0 = 0 ∧
    (∀ i, 0 ≤ phi.getD i 0) ∧
    (∀ pz : Bool, ∀ cz ≤ k, D ≤ phi.getD (horIdx k true pz cz) 0) ∧
    (∀ (az pz : Bool) (cz : ℕ) (py : Bool) (cy : ℕ),
      cz ≤ k → cy ≤ k → (az = true → 0 < cy) → (az = false → cy < k) →
      horCellLhs k lN lD rhoN rhoD dD phi u1 u0 az pz cz py cy ≤
        -dN * lD * rhoN * phi.getD (horIdx k az pz cz) 0) := by
  simp only [checkHorCert, Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq,
    allBool_eq_true_iff, allNat_eq_true_iff] at h
  rcases h with ⟨⟨⟨⟨⟨hphi0, hu10⟩, hu00⟩, hnn⟩, hmin⟩, hcell⟩
  refine ⟨hphi0, hu10, hu00, getD_nonneg_of_all hnn,
    fun pz cz hcz ↦ hmin pz cz (Nat.lt_succ_of_le hcz), ?_⟩
  intro az pz cz py cy hcz hcy hpos hlt
  have hc := hcell az pz cz (Nat.lt_succ_of_le hcz) py cy (Nat.lt_succ_of_le hcy)
  have hnot : ((az && (cy == 0)) || (!az && (cy == k))) = false := by
    cases az with
    | false =>
      have hne : cy ≠ k := Nat.ne_of_lt (hlt rfl)
      simp [hne]
    | true =>
      have hne : cy ≠ 0 := Nat.ne_of_gt (hpos rfl)
      simp [hne]
  simpa only [horCellOK, hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hc

private lemma checkHorCert_lower_spec {k : ℕ} {lN lD rhoN rhoD dN dD D : ℤ}
    {phi u1 u0 : List ℤ}
    (h : checkHorCert k false lN lD rhoN rhoD dN dD D phi u1 u0 = true) :
    phi.getD 0 0 = 0 ∧
    u1.getD 0 0 = 0 ∧
    u0.getD 0 0 = 0 ∧
    (∀ i, 0 ≤ phi.getD i 0) ∧
    D ≤ phi.getD (horIdx k true false 0) 0 ∧
    (∀ (az pz : Bool) (cz : ℕ) (py : Bool) (cy : ℕ),
      cz ≤ k → cy ≤ k → (az = true → 0 < cy) → (az = false → cy < k) →
      dN * lD * rhoN * (if az then D else 0) ≤
        horCellLhs k lN lD rhoN rhoD dD phi u1 u0 az pz cz py cy) := by
  simp only [checkHorCert, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    allBool_eq_true_iff, allNat_eq_true_iff] at h
  rcases h with ⟨⟨⟨⟨⟨hphi0, hu10⟩, hu00⟩, hnn⟩, hmin⟩, hcell⟩
  refine ⟨hphi0, hu10, hu00, getD_nonneg_of_all hnn, hmin, ?_⟩
  intro az pz cz py cy hcz hcy hpos hlt
  have hc := hcell az pz cz (Nat.lt_succ_of_le hcz) py cy (Nat.lt_succ_of_le hcy)
  have hnot : ((az && (cy == 0)) || (!az && (cy == k))) = false := by
    cases az with
    | false =>
      have hne : cy ≠ k := Nat.ne_of_lt (hlt rfl)
      simp [hne]
    | true =>
      have hne : cy ≠ 0 := Nat.ne_of_gt (hpos rfl)
      simp [hne]
  simpa only [horCellOK, hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hc

end CertificateChecker

/-! ### Horocycle-local functional and directed-edge telescoping -/

section HorocycleFunctional

private def horOcc {k : ℕ} (A : Finset (RegularTreeBranch k))
    (x : RegularTreeBranch k) : Bool :=
  if x ∈ A then true else false

private def horChildCount (k : ℕ) (A : Finset (RegularTreeBranch k))
    (x : RegularTreeBranch k) : ℕ :=
  (Finset.univ.filter fun c : Fin k ↦ treeHorChild x c ∈ A).card

private def horStateIdx {k : ℕ} (hk : 1 ≤ k) (A : Finset (RegularTreeBranch k))
    (x : RegularTreeBranch k) : ℕ :=
  horIdx k (horOcc A x) (horOcc A (treeHorParent hk x)) (horChildCount k A x)

private def horSupport (k : ℕ) (A : Finset (RegularTreeBranch k)) :
    Finset (RegularTreeBranch k) :=
  A ∪ A.biUnion fun u ↦ (regularTreeBranchGraph k).neighborFinset u

private def horInfCount {k : ℕ} (hk : 1 ≤ k) (A : Finset (RegularTreeBranch k))
    (x : RegularTreeBranch k) : ℕ :=
  (if treeHorParent hk x ∈ A then 1 else 0) + horChildCount k A x

private noncomputable def flipRate {k : ℕ} (hk : 1 ≤ k) (rate : ℝ)
    (A : Finset (RegularTreeBranch k)) (w : RegularTreeBranch k) : ℝ :=
  if w ∈ A then 1 else rate * (horInfCount hk A w : ℝ)

private def flipSet {k : ℕ} (A : Finset (RegularTreeBranch k))
    (w : RegularTreeBranch k) : Finset (RegularTreeBranch k) :=
  if w ∈ A then A.erase w else insert w A

private noncomputable def horWeight {k : ℕ} (hk : 1 ≤ k) (r : ℝ) (phi : List ℤ)
    (A : Finset (RegularTreeBranch k)) : ℝ :=
  ∑ x ∈ horSupport k A, r ^ treeHorHeight x * (phi.getD (horStateIdx hk A x) 0 : ℝ)

private lemma subset_horSupport {k : ℕ} (A : Finset (RegularTreeBranch k)) :
    A ⊆ horSupport k A :=
  Finset.subset_union_left

private lemma mem_horSupport_of_adj {k : ℕ} {A : Finset (RegularTreeBranch k)}
    {u v : RegularTreeBranch k} (hu : u ∈ A) (hadj : (regularTreeBranchGraph k).Adj u v) :
    v ∈ horSupport k A :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, (mem_neighborFinset _ u v).mpr hadj⟩)

private lemma horSupport_empty (k : ℕ) : horSupport k ∅ = ∅ := by
  simp [horSupport]

private lemma horChildCount_le (k : ℕ) (A : Finset (RegularTreeBranch k))
    (x : RegularTreeBranch k) : horChildCount k A x ≤ k := by
  calc
    horChildCount k A x ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := Fintype.card_fin k

private lemma horChildCount_pos_of_child_mem {k : ℕ} (hk : 1 ≤ k)
    {A : Finset (RegularTreeBranch k)} {y z : RegularTreeBranch k}
    (hz : treeHorParent hk z = y) (hmem : z ∈ A) : 0 < horChildCount k A y := by
  obtain ⟨c, rfl⟩ := (treeHorParent_eq_iff hk y z).mp hz
  exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hmem⟩⟩

private lemma horChildCount_lt_of_child_notMem {k : ℕ} (hk : 1 ≤ k)
    {A : Finset (RegularTreeBranch k)} {y z : RegularTreeBranch k}
    (hz : treeHorParent hk z = y) (hnot : z ∉ A) : horChildCount k A y < k := by
  obtain ⟨c, rfl⟩ := (treeHorParent_eq_iff hk y z).mp hz
  have hss : (Finset.univ.filter fun c' : Fin k ↦ treeHorChild y c' ∈ A) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    have hc : c ∈ Finset.univ.filter fun c' : Fin k ↦ treeHorChild y c' ∈ A := by
      rw [heq]; exact Finset.mem_univ c
    exact hnot (Finset.mem_filter.mp hc).2
  simpa only [horChildCount, Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss

private lemma horStateIdx_eq_zero_of_notMem_horSupport {k : ℕ} (hk : 1 ≤ k)
    {A : Finset (RegularTreeBranch k)} {x : RegularTreeBranch k}
    (hx : x ∉ horSupport k A) : horStateIdx hk A x = 0 := by
  have hxA : x ∉ A := fun h ↦ hx (subset_horSupport A h)
  have hpA : treeHorParent hk x ∉ A := fun h ↦
    hx (mem_horSupport_of_adj h (adj_treeHorParent hk x).symm)
  have hc0 : horChildCount k A x = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ hmem ↦ ?_)
    have hadj : (regularTreeBranchGraph k).Adj (treeHorChild x c) x := by
      simpa only [treeHorParent_treeHorChild] using adj_treeHorParent hk (treeHorChild x c)
    exact hx (mem_horSupport_of_adj hmem hadj)
  simp [horStateIdx, horIdx, horOcc, hxA, hpA, hc0]

private lemma horInfCount_eq_card_neighbor_inter {k : ℕ} (hk : 1 ≤ k)
    (A : Finset (RegularTreeBranch k)) (x : RegularTreeBranch k) :
    horInfCount hk A x = ((regularTreeBranchGraph k).neighborFinset x ∩ A).card := by
  rw [neighborFinset_regularTreeBranchGraph_eq_hor hk x]
  have hnot : treeHorParent hk x ∉ Finset.univ.image (treeHorChild x) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro c hc
    exact treeHorParent_ne_treeHorChild hk x c hc.symm
  have hch_eq : ((Finset.univ.image (treeHorChild x)) ∩ A).card = horChildCount k A x := by
    have hset : (Finset.univ.image (treeHorChild x)) ∩ A =
        (Finset.univ.filter fun c : Fin k ↦ treeHorChild x c ∈ A).image (treeHorChild x) := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨c, rfl⟩, hv⟩; exact ⟨c, hv, rfl⟩
      · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
    rw [hset, Finset.card_image_of_injective _ (injective_treeHorChild x)]
    rfl
  by_cases hp : treeHorParent hk x ∈ A
  · have hins : insert (treeHorParent hk x) (Finset.univ.image (treeHorChild x)) ∩ A =
        insert (treeHorParent hk x) ((Finset.univ.image (treeHorChild x)) ∩ A) := by
      ext v; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, hv⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, hv⟩
      · rintro (rfl | ⟨h, hv⟩)
        · exact ⟨Or.inl rfl, hp⟩
        · exact ⟨Or.inr h, hv⟩
    have hnot' : treeHorParent hk x ∉ (Finset.univ.image (treeHorChild x)) ∩ A :=
      fun h ↦ hnot (Finset.mem_inter.mp h).1
    rw [hins, Finset.card_insert_of_notMem hnot', hch_eq]
    simp [horInfCount, hp, add_comm]
  · have hins : insert (treeHorParent hk x) (Finset.univ.image (treeHorChild x)) ∩ A =
        (Finset.univ.image (treeHorChild x)) ∩ A := by
      ext v; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, hv⟩
        · exact absurd hv hp
        · exact ⟨h, hv⟩
      · rintro ⟨h, hv⟩; exact ⟨Or.inr h, hv⟩
    rw [hins, hch_eq]
    simp [horInfCount, hp]

private lemma flipRate_eq_zero_of_notMem_horSupport {k : ℕ} (hk : 1 ≤ k) (rate : ℝ)
    {A : Finset (RegularTreeBranch k)} {w : RegularTreeBranch k}
    (hw : w ∉ horSupport k A) : flipRate hk rate A w = 0 := by
  have hwA : w ∉ A := fun h ↦ hw (subset_horSupport A h)
  have hinf0 : horInfCount hk A w = 0 := by
    rw [horInfCount_eq_card_neighbor_inter hk A w, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hadj, huA⟩ := Finset.mem_inter.mp hu
    exact hw (mem_horSupport_of_adj huA ((mem_neighborFinset _ w u).mp hadj).symm)
  simp [flipRate, hwA, hinf0]

private lemma mem_flipSet_iff {k : ℕ} (A : Finset (RegularTreeBranch k))
    (w x : RegularTreeBranch k) :
    x ∈ flipSet A w ↔ if x = w then w ∉ A else x ∈ A := by
  by_cases hw : w ∈ A <;> by_cases hxw : x = w <;> simp [flipSet, hw, hxw]

private lemma horOcc_flipSet_self {k : ℕ} (A : Finset (RegularTreeBranch k))
    (w : RegularTreeBranch k) : horOcc (flipSet A w) w = !horOcc A w := by
  by_cases hw : w ∈ A <;> simp [horOcc, flipSet, hw]

private lemma horOcc_flipSet_ne {k : ℕ} (A : Finset (RegularTreeBranch k))
    {w x : RegularTreeBranch k} (h : x ≠ w) : horOcc (flipSet A w) x = horOcc A x := by
  simp [horOcc, mem_flipSet_iff, h]

private lemma horChildCount_flipSet_parent {k : ℕ} (hk : 1 ≤ k)
    (A : Finset (RegularTreeBranch k)) (w : RegularTreeBranch k) :
    horChildCount k (flipSet A w) (treeHorParent hk w) =
      if w ∈ A then horChildCount k A (treeHorParent hk w) - 1
      else horChildCount k A (treeHorParent hk w) + 1 := by
  let y := treeHorParent hk w
  obtain ⟨c₀, hc₀⟩ := (treeHorParent_eq_iff hk y w).mp rfl
  let F : Finset (Fin k) := Finset.univ.filter fun c : Fin k ↦ treeHorChild y c ∈ A
  let F' : Finset (Fin k) := Finset.univ.filter fun c : Fin k ↦ treeHorChild y c ∈ flipSet A w
  by_cases hw : w ∈ A
  · have hmem : c₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀ ▸ hw⟩
    have heq : F' = F.erase c₀ := by
      ext c
      simp only [F', F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        mem_flipSet_iff]
      by_cases hc : c = c₀
      · subst hc; simp [hc₀.symm, hw]
      · have hne : treeHorChild y c ≠ w := by
          rw [hc₀]; exact fun h ↦ hc (injective_treeHorChild y h)
        simp [hc, hne]
    simp only [horChildCount, hw, ↓reduceIte]
    change F'.card = F.card - 1
    rw [heq, Finset.card_erase_of_mem hmem]
  · have hnot : c₀ ∉ F := fun h ↦ hw (hc₀ ▸ (Finset.mem_filter.mp h).2)
    have heq : F' = insert c₀ F := by
      ext c
      simp only [F', F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        mem_flipSet_iff]
      by_cases hc : c = c₀
      · subst hc; simp [hc₀.symm, hw]
      · have hne : treeHorChild y c ≠ w := by
          rw [hc₀]; exact fun h ↦ hc (injective_treeHorChild y h)
        simp [hc, hne]
    simp only [horChildCount, hw, ↓reduceIte]
    change F'.card = F.card + 1
    rw [heq, Finset.card_insert_of_notMem hnot]

private lemma horChildCount_flipSet_of_ne_parent {k : ℕ} (hk : 1 ≤ k)
    (A : Finset (RegularTreeBranch k)) {w x : RegularTreeBranch k}
    (hx : x ≠ treeHorParent hk w) :
    horChildCount k (flipSet A w) x = horChildCount k A x := by
  dsimp only [horChildCount]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_flipSet_iff]
  have hne : treeHorChild x c ≠ w := fun h ↦ by
    apply hx
    have := congrArg (treeHorParent hk) h
    rw [treeHorParent_treeHorChild] at this
    exact this
  simp [hne]

private lemma treeHorParent_ne_self {k : ℕ} (hk : 1 ≤ k) (x : RegularTreeBranch k) :
    treeHorParent hk x ≠ x := by
  intro h
  have := congrArg treeHorHeight h
  rw [treeHorHeight_treeHorParent] at this
  omega

private lemma treeHorChild_ne_self {k : ℕ} (x : RegularTreeBranch k) (c : Fin k) :
    treeHorChild x c ≠ x := by
  intro h
  have := congrArg treeHorHeight h
  rw [treeHorHeight_treeHorChild] at this
  omega

private lemma horStateIdx_flipSet_self {k : ℕ} (hk : 1 ≤ k)
    (A : Finset (RegularTreeBranch k)) (w : RegularTreeBranch k) :
    horStateIdx hk (flipSet A w) w =
      horIdx k (!horOcc A w) (horOcc A (treeHorParent hk w)) (horChildCount k A w) := by
  dsimp only [horStateIdx]
  rw [horOcc_flipSet_self, horOcc_flipSet_ne A (treeHorParent_ne_self hk w),
    horChildCount_flipSet_of_ne_parent hk A (treeHorParent_ne_self hk w).symm]

private lemma horStateIdx_flipSet_parent {k : ℕ} (hk : 1 ≤ k)
    (A : Finset (RegularTreeBranch k)) (w : RegularTreeBranch k) :
    horStateIdx hk (flipSet A w) (treeHorParent hk w) =
      horIdx k (horOcc A (treeHorParent hk w))
        (horOcc A (treeHorParent hk (treeHorParent hk w)))
        (if w ∈ A then horChildCount k A (treeHorParent hk w) - 1
         else horChildCount k A (treeHorParent hk w) + 1) := by
  have hne2 : treeHorParent hk (treeHorParent hk w) ≠ w := by
    intro h
    have := congrArg treeHorHeight h
    simp only [treeHorHeight_treeHorParent] at this
    omega
  dsimp only [horStateIdx]
  rw [horOcc_flipSet_ne A (treeHorParent_ne_self hk w),
    horOcc_flipSet_ne A hne2, horChildCount_flipSet_parent hk A w]

private lemma horStateIdx_flipSet_child {k : ℕ} (hk : 1 ≤ k)
    (A : Finset (RegularTreeBranch k)) (w : RegularTreeBranch k) (c : Fin k) :
    horStateIdx hk (flipSet A w) (treeHorChild w c) =
      horIdx k (horOcc A (treeHorChild w c)) (!horOcc A w)
        (horChildCount k A (treeHorChild w c)) := by
  have hne : treeHorChild w c ≠ treeHorParent hk w := (treeHorParent_ne_treeHorChild hk w c).symm
  dsimp only [horStateIdx]
  rw [horOcc_flipSet_ne A (treeHorChild_ne_self w c), treeHorParent_treeHorChild,
    horOcc_flipSet_self, horChildCount_flipSet_of_ne_parent hk A hne]

private lemma horStateIdx_flipSet_other {k : ℕ} (hk : 1 ≤ k)
    (A : Finset (RegularTreeBranch k)) {w x : RegularTreeBranch k}
    (h1 : x ≠ w) (h2 : x ≠ treeHorParent hk w) (h3 : treeHorParent hk x ≠ w) :
    horStateIdx hk (flipSet A w) x = horStateIdx hk A x := by
  dsimp only [horStateIdx]
  rw [horOcc_flipSet_ne A h1, horOcc_flipSet_ne A h3,
    horChildCount_flipSet_of_ne_parent hk A h2]

private lemma horWeight_eq_sum_of_subset {k : ℕ} (hk : 1 ≤ k) (r : ℝ) {phi : List ℤ}
    (hphi0 : phi.getD 0 0 = 0) {A U : Finset (RegularTreeBranch k)}
    (hsub : horSupport k A ⊆ U) :
    horWeight hk r phi A =
      ∑ x ∈ U, r ^ treeHorHeight x * (phi.getD (horStateIdx hk A x) 0 : ℝ) := by
  dsimp only [horWeight]
  refine Finset.sum_subset hsub fun x _ hx ↦ ?_
  rw [horStateIdx_eq_zero_of_notMem_horSupport hk hx, hphi0, Int.cast_zero, mul_zero]

private lemma horWeight_flip_sub {k : ℕ} (hk : 1 ≤ k) (r : ℝ) {phi : List ℤ}
    (hphi0 : phi.getD 0 0 = 0) (A : Finset (RegularTreeBranch k))
    (w : RegularTreeBranch k) :
    horWeight hk r phi (flipSet A w) - horWeight hk r phi A =
      r ^ treeHorHeight w *
        ((phi.getD (horIdx k (!horOcc A w) (horOcc A (treeHorParent hk w))
            (horChildCount k A w)) 0 : ℝ) -
          (phi.getD (horStateIdx hk A w) 0 : ℝ)) +
      r ^ treeHorHeight (treeHorParent hk w) *
        ((phi.getD (horIdx k (horOcc A (treeHorParent hk w))
            (horOcc A (treeHorParent hk (treeHorParent hk w)))
            (if w ∈ A then horChildCount k A (treeHorParent hk w) - 1
             else horChildCount k A (treeHorParent hk w) + 1)) 0 : ℝ) -
          (phi.getD (horStateIdx hk A (treeHorParent hk w)) 0 : ℝ)) +
      ∑ c : Fin k, r ^ treeHorHeight (treeHorChild w c) *
        ((phi.getD (horIdx k (horOcc A (treeHorChild w c)) (!horOcc A w)
            (horChildCount k A (treeHorChild w c))) 0 : ℝ) -
          (phi.getD (horStateIdx hk A (treeHorChild w c)) 0 : ℝ)) := by
  let Ch : Finset (RegularTreeBranch k) := Finset.univ.image (treeHorChild w)
  let N : Finset (RegularTreeBranch k) := insert w (insert (treeHorParent hk w) Ch)
  let U : Finset (RegularTreeBranch k) := horSupport k A ∪ horSupport k (flipSet A w) ∪ N
  have hsubA : horSupport k A ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hsubF : horSupport k (flipSet A w) ⊆ U :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hsubN : N ⊆ U := Finset.subset_union_right
  rw [horWeight_eq_sum_of_subset hk r hphi0 hsubF, horWeight_eq_sum_of_subset hk r hphi0 hsubA,
    ← Finset.sum_sub_distrib]
  have hterm (x : RegularTreeBranch k) :
      r ^ treeHorHeight x * (phi.getD (horStateIdx hk (flipSet A w) x) 0 : ℝ) -
        r ^ treeHorHeight x * (phi.getD (horStateIdx hk A x) 0 : ℝ) =
      r ^ treeHorHeight x * ((phi.getD (horStateIdx hk (flipSet A w) x) 0 : ℝ) -
        (phi.getD (horStateIdx hk A x) 0 : ℝ)) := by ring
  simp_rw [hterm]
  rw [← Finset.sum_subset hsubN]
  · have hw_not : w ∉ insert (treeHorParent hk w) Ch := by
      simp only [Finset.mem_insert, Ch, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists]
      exact ⟨(treeHorParent_ne_self hk w).symm, fun c hc ↦ treeHorChild_ne_self w c hc⟩
    have hp_not : treeHorParent hk w ∉ Ch := by
      simp only [Ch, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro c hc
      exact treeHorParent_ne_treeHorChild hk w c hc.symm
    dsimp only [N]
    rw [Finset.sum_insert hw_not, Finset.sum_insert hp_not,
      Finset.sum_image (fun c₁ _ c₂ _ h ↦ injective_treeHorChild w h)]
    rw [horStateIdx_flipSet_self hk A w, horStateIdx_flipSet_parent hk A w]
    simp_rw [horStateIdx_flipSet_child hk A w]
    ring
  · intro x _ hxN
    have h1 : x ≠ w := fun h ↦ hxN (by simp [N, h])
    have h2 : x ≠ treeHorParent hk w := fun h ↦ hxN (by simp [N, h])
    have h3 : treeHorParent hk x ≠ w := fun h ↦ by
      obtain ⟨c, rfl⟩ := (treeHorParent_eq_iff hk w x).mp h
      exact hxN (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩)))
    rw [horStateIdx_flipSet_other hk A h1 h2 h3, sub_self, mul_zero]

private lemma abs_horWeight_flip_sub_le {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r)
    {phi : List ℤ} (hphi0 : phi.getD 0 0 = 0) (A : Finset (RegularTreeBranch k))
    (w : RegularTreeBranch k) :
    let B : ℝ := ((phi.map Int.natAbs).sum : ℝ)
    |horWeight hk r phi (flipSet A w) - horWeight hk r phi A| ≤
      2 * B * (r ^ treeHorHeight w + r ^ treeHorHeight (treeHorParent hk w) +
        (k : ℝ) * r ^ (treeHorHeight w + 1)) := by
  intro B
  have hB : ∀ i, |(phi.getD i 0 : ℝ)| ≤ B := abs_getD_le_sum_natAbs phi
  have hdiff (i j : ℕ) : |(phi.getD i 0 : ℝ) - (phi.getD j 0 : ℝ)| ≤ 2 * B := by
    calc
      |(phi.getD i 0 : ℝ) - (phi.getD j 0 : ℝ)|
          ≤ |(phi.getD i 0 : ℝ)| + |(phi.getD j 0 : ℝ)| := abs_sub _ _
      _ ≤ B + B := add_le_add (hB i) (hB j)
      _ = 2 * B := by ring
  rw [horWeight_flip_sub hk r hphi0 A w]
  have h1 : |r ^ treeHorHeight w *
      ((phi.getD (horIdx k (!horOcc A w) (horOcc A (treeHorParent hk w))
          (horChildCount k A w)) 0 : ℝ) -
        (phi.getD (horStateIdx hk A w) 0 : ℝ))| ≤ 2 * B * r ^ treeHorHeight w := by
    rw [abs_mul, abs_of_nonneg (zpow_nonneg hr0.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hdiff _ _) (zpow_nonneg hr0.le _)
  have h2 : |r ^ treeHorHeight (treeHorParent hk w) *
      ((phi.getD (horIdx k (horOcc A (treeHorParent hk w))
          (horOcc A (treeHorParent hk (treeHorParent hk w)))
          (if w ∈ A then horChildCount k A (treeHorParent hk w) - 1
           else horChildCount k A (treeHorParent hk w) + 1)) 0 : ℝ) -
        (phi.getD (horStateIdx hk A (treeHorParent hk w)) 0 : ℝ))| ≤
      2 * B * r ^ treeHorHeight (treeHorParent hk w) := by
    rw [abs_mul, abs_of_nonneg (zpow_nonneg hr0.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hdiff _ _) (zpow_nonneg hr0.le _)
  have h3 : |∑ c : Fin k, r ^ treeHorHeight (treeHorChild w c) *
      ((phi.getD (horIdx k (horOcc A (treeHorChild w c)) (!horOcc A w)
          (horChildCount k A (treeHorChild w c))) 0 : ℝ) -
        (phi.getD (horStateIdx hk A (treeHorChild w c)) 0 : ℝ))| ≤
      2 * B * ((k : ℝ) * r ^ (treeHorHeight w + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ c ∈ (Finset.univ : Finset (Fin k)),
        |r ^ treeHorHeight (treeHorChild w c) *
          ((phi.getD (horIdx k (horOcc A (treeHorChild w c)) (!horOcc A w)
              (horChildCount k A (treeHorChild w c))) 0 : ℝ) -
            (phi.getD (horStateIdx hk A (treeHorChild w c)) 0 : ℝ))| ≤
          2 * B * r ^ (treeHorHeight w + 1) := by
      intro c _
      rw [treeHorHeight_treeHorChild, abs_mul, abs_of_nonneg (zpow_nonneg hr0.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hdiff _ _) (zpow_nonneg hr0.le _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| :=
    fun a b c ↦ (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
  refine (htri _ _ _).trans ?_
  linarith

private lemma abs_horWeight_insert_sub_le {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) {phi : List ℤ} (hphi0 : phi.getD 0 0 = 0)
    (A : Finset (RegularTreeBranch k)) {u v : RegularTreeBranch k}
    (hadj : (regularTreeBranchGraph k).Adj u v) :
    let B : ℝ := ((phi.map Int.natAbs).sum : ℝ)
    |horWeight hk r phi (insert v A) - horWeight hk r phi A| ≤
      (2 * B * ((k + 2 : ℕ) : ℝ) * r⁻¹ ^ 2) * r ^ treeHorHeight u := by
  intro B
  have hB_nn : 0 ≤ B := Nat.cast_nonneg _
  by_cases hv : v ∈ A
  · rw [Finset.insert_eq_of_mem hv, sub_self, abs_zero]
    positivity
  · have hflip : insert v A = flipSet A v := by simp [flipSet, hv]
    rw [hflip]
    refine (abs_horWeight_flip_sub_le hk hr0 hphi0 A v).trans ?_
    have hdiff := abs_sub_treeHorHeight_of_adj hk hadj
    have hge1 : treeHorHeight u - 1 ≤ treeHorHeight v := by linarith [(abs_le.mp hdiff.le).1]
    have hpow1 : r ^ treeHorHeight v ≤ r ^ (treeHorHeight u - 2) :=
      zpow_le_zpow_right_of_le_one₀ hr0 hr1 (by omega)
    have hpow2 : r ^ treeHorHeight (treeHorParent hk v) ≤ r ^ (treeHorHeight u - 2) := by
      rw [treeHorHeight_treeHorParent]
      exact zpow_le_zpow_right_of_le_one₀ hr0 hr1 (by omega)
    have hpow3 : r ^ (treeHorHeight v + 1) ≤ r ^ (treeHorHeight u - 2) :=
      zpow_le_zpow_right_of_le_one₀ hr0 hr1 (by omega)
    have hpow_eq : r ^ (treeHorHeight u - 2) = r⁻¹ ^ 2 * r ^ treeHorHeight u := by
      rw [zpow_sub₀ hr0.ne', show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
        div_eq_inv_mul, inv_pow]
    have hsum_le : r ^ treeHorHeight v + r ^ treeHorHeight (treeHorParent hk v) +
        (k : ℝ) * r ^ (treeHorHeight v + 1) ≤
        ((k + 2 : ℕ) : ℝ) * (r⁻¹ ^ 2 * r ^ treeHorHeight u) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h3' := mul_le_mul_of_nonneg_left hpow3 hk_nn
      push_cast
      rw [← hpow_eq]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 2 * B)
    linarith

private lemma treeInfGen_eq_sum_horSupport {k : ℕ} (hk : 1 ≤ k) (rate : ℝ)
    (F : Finset (RegularTreeBranch k) → ℝ) (A : Finset (RegularTreeBranch k)) :
    treeInfGen k rate F A =
      ∑ w ∈ horSupport k A, flipRate hk rate A w * (F (flipSet A w) - F A) := by
  let T := regularTreeBranchGraph k
  rw [treeInfGen_def]
  have hrec : ∑ u ∈ A, (F (A.erase u) - F A) =
      ∑ w ∈ horSupport k A, if w ∈ A then F (A.erase w) - F A else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (subset_horSupport A)]
  have harr : ∑ u ∈ A, ∑ v ∈ T.neighborFinset u, (F (insert v A) - F A) =
      ∑ w ∈ horSupport k A,
        if w ∈ A then 0 else (horInfCount hk A w : ℝ) * (F (insert w A) - F A) := by
    have h1 : ∀ u ∈ A, ∑ v ∈ T.neighborFinset u, (F (insert v A) - F A) =
        ∑ w ∈ horSupport k A, if T.Adj u w then F (insert w A) - F A else 0 := by
      intro u hu
      have hsub : T.neighborFinset u ⊆ horSupport k A :=
        fun v hv ↦ mem_horSupport_of_adj hu ((mem_neighborFinset T u v).mp hv)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hadj : T.Adj u v := (mem_neighborFinset T u v).mp hv
        simp [hadj]
      · intro v _ hv
        have hnot : ¬ T.Adj u v := fun h ↦ hv ((mem_neighborFinset T u v).mpr h)
        simp [hnot]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w ∈ A
    · simp [hw, Finset.insert_eq_of_mem hw]
    · simp only [hw, ↓reduceIte]
      have hfil : ∑ u ∈ A, (if T.Adj u w then F (insert w A) - F A else 0) =
          ∑ _u ∈ T.neighborFinset w ∩ A, (F (insert w A) - F A) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext u
        simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset]
        exact ⟨fun ⟨hu, hadj⟩ ↦ ⟨hadj.symm, hu⟩, fun ⟨hadj, hu⟩ ↦ ⟨hu, hadj.symm⟩⟩
      rw [hfil, Finset.sum_const, nsmul_eq_mul, horInfCount_eq_card_neighbor_inter hk A w]
  rw [hrec, harr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ A <;> simp [flipRate, flipSet, hw, mul_assoc]

private lemma sum_horChild_eq_sum_parent_filter {k : ℕ} (hk : 1 ≤ k)
    {S₀ S : Finset (RegularTreeBranch k)}
    (hch : ∀ w ∈ S₀, ∀ c : Fin k, treeHorChild w c ∈ S)
    (f : RegularTreeBranch k → RegularTreeBranch k → ℝ) :
    ∑ w ∈ S₀, ∑ c : Fin k, f w (treeHorChild w c) =
      ∑ z ∈ S.filter (fun z ↦ treeHorParent hk z ∈ S₀), f (treeHorParent hk z) z := by
  have hsig : ∑ w ∈ S₀, ∑ c : Fin k, f w (treeHorChild w c) =
      ∑ p ∈ S₀.sigma (fun _ ↦ (Finset.univ : Finset (Fin k))), f p.1 (treeHorChild p.1 p.2) :=
    Finset.sum_sigma' S₀ (fun _ ↦ (Finset.univ : Finset (Fin k)))
      (fun w c ↦ f w (treeHorChild w c))
  rw [hsig]
  refine Finset.sum_bij (fun p _ ↦ treeHorChild p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hw : p.1 ∈ S₀ := (Finset.mem_sigma.mp hp).1
    exact Finset.mem_filter.mpr ⟨hch p.1 hw p.2, by rwa [treeHorParent_treeHorChild]⟩
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.1 = p₂.1 := by
      have := congrArg (treeHorParent hk) heq
      rwa [treeHorParent_treeHorChild, treeHorParent_treeHorChild] at this
    cases p₁ with
    | mk w₁ c₁ =>
      cases p₂ with
      | mk w₂ c₂ =>
        dsimp only at h1 heq
        subst h1
        have h2 : c₁ = c₂ := injective_treeHorChild w₁ heq
        subst h2
        rfl
  · intro z hz
    obtain ⟨_, hyS₀⟩ := Finset.mem_filter.mp hz
    obtain ⟨c, hc⟩ := (treeHorParent_eq_iff hk (treeHorParent hk z) z).mp rfl
    exact ⟨⟨treeHorParent hk z, c⟩,
      Finset.mem_sigma.mpr ⟨hyS₀, Finset.mem_univ c⟩, hc.symm⟩
  · intro p _
    rw [treeHorParent_treeHorChild]

private lemma treeInfGen_horWeight_eq_sum_cell {k : ℕ} (hk : 1 ≤ k) {r rate : ℝ} (hr0 : 0 < r)
    {phi u1 u0 : List ℤ} (hphi0 : phi.getD 0 0 = 0) (hu10 : u1.getD 0 0 = 0)
    (hu00 : u0.getD 0 0 = 0) (A : Finset (RegularTreeBranch k)) :
    treeInfGen k rate (horWeight hk r phi) A =
      ∑ z ∈ horSupport k (horSupport k A),
        let y := treeHorParent hk z
        let sz := horStateIdx hk A z
        let sy := horStateIdx hk A y
        let cz := horChildCount k A z
        let az := horOcc A z
        let pz := horOcc A y
        let ay := pz
        let py := horOcc A (treeHorParent hk y)
        let cy := horChildCount k A y
        r ^ treeHorHeight y * (
          r * (flipRate hk rate A z *
                ((phi.getD (horIdx k (!az) pz cz) 0 : ℝ) - (phi.getD sz 0 : ℝ)) +
              ((cz : ℝ) * (u1.getD sz 0 : ℝ) + ((k - cz : ℕ) : ℝ) * (u0.getD sz 0 : ℝ)) +
              flipRate hk rate A y *
                ((phi.getD (horIdx k az (!ay) cz) 0 : ℝ) - (phi.getD sz 0 : ℝ))) +
          (flipRate hk rate A z *
            ((phi.getD (horIdx k ay py (if z ∈ A then cy - 1 else cy + 1)) 0 : ℝ) -
              (phi.getD sy 0 : ℝ)) -
            (if z ∈ A then (u1.getD sy 0 : ℝ) else (u0.getD sy 0 : ℝ)))) := by
  let S₀ := horSupport k A
  let S := horSupport k S₀
  have hS₀_sub : S₀ ⊆ S := subset_horSupport S₀
  have hch_mem : ∀ w ∈ S₀, ∀ c : Fin k, treeHorChild w c ∈ S := by
    intro w hw c
    have hadj : (regularTreeBranchGraph k).Adj w (treeHorChild w c) := by
      have h := adj_treeHorParent hk (treeHorChild w c)
      rw [treeHorParent_treeHorChild] at h
      exact h.symm
    exact mem_horSupport_of_adj hw hadj
  rw [treeInfGen_eq_sum_horSupport hk rate (horWeight hk r phi) A]
  conv_lhs =>
    arg 2; ext w
    rw [horWeight_flip_sub hk r hphi0 A, mul_add, mul_add]
  conv_lhs =>
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- 1. Extend local sum from S₀ to S
  have hloc : ∑ w ∈ S₀, flipRate hk rate A w * (r ^ treeHorHeight w *
      ((phi.getD (horIdx k (!horOcc A w) (horOcc A (treeHorParent hk w))
          (horChildCount k A w)) 0 : ℝ) -
        (phi.getD (horStateIdx hk A w) 0 : ℝ))) =
      ∑ z ∈ S, flipRate hk rate A z * (r ^ treeHorHeight z *
        ((phi.getD (horIdx k (!horOcc A z) (horOcc A (treeHorParent hk z))
            (horChildCount k A z)) 0 : ℝ) -
          (phi.getD (horStateIdx hk A z) 0 : ℝ))) :=
    Finset.sum_subset hS₀_sub fun z _ hz ↦ by
      rw [flipRate_eq_zero_of_notMem_horSupport hk rate hz, zero_mul]
  -- 2. Extend parent-cross sum from S₀ to S
  have hpar_cr : ∑ w ∈ S₀, flipRate hk rate A w * (r ^ treeHorHeight (treeHorParent hk w) *
      ((phi.getD (horIdx k (horOcc A (treeHorParent hk w))
          (horOcc A (treeHorParent hk (treeHorParent hk w)))
          (if w ∈ A then horChildCount k A (treeHorParent hk w) - 1
           else horChildCount k A (treeHorParent hk w) + 1)) 0 : ℝ) -
        (phi.getD (horStateIdx hk A (treeHorParent hk w)) 0 : ℝ))) =
      ∑ z ∈ S, flipRate hk rate A z * (r ^ treeHorHeight (treeHorParent hk z) *
        ((phi.getD (horIdx k (horOcc A (treeHorParent hk z))
            (horOcc A (treeHorParent hk (treeHorParent hk z)))
            (if z ∈ A then horChildCount k A (treeHorParent hk z) - 1
             else horChildCount k A (treeHorParent hk z) + 1)) 0 : ℝ) -
          (phi.getD (horStateIdx hk A (treeHorParent hk z)) 0 : ℝ))) :=
    Finset.sum_subset hS₀_sub fun z _ hz ↦ by
      rw [flipRate_eq_zero_of_notMem_horSupport hk rate hz, zero_mul]
  -- 3. Reindex child-cross sum from S₀ × Fin k onto S
  have hch_cr : ∑ w ∈ S₀, flipRate hk rate A w * ∑ c : Fin k,
      r ^ treeHorHeight (treeHorChild w c) *
        ((phi.getD (horIdx k (horOcc A (treeHorChild w c)) (!horOcc A w)
            (horChildCount k A (treeHorChild w c))) 0 : ℝ) -
          (phi.getD (horStateIdx hk A (treeHorChild w c)) 0 : ℝ)) =
      ∑ z ∈ S, flipRate hk rate A (treeHorParent hk z) * (r ^ treeHorHeight z *
        ((phi.getD (horIdx k (horOcc A z) (!horOcc A (treeHorParent hk z))
            (horChildCount k A z)) 0 : ℝ) -
          (phi.getD (horStateIdx hk A z) 0 : ℝ))) := by
    simp_rw [Finset.mul_sum]
    rw [sum_horChild_eq_sum_parent_filter hk hch_mem (fun y z ↦
      flipRate hk rate A y * (r ^ treeHorHeight z *
        ((phi.getD (horIdx k (horOcc A z) (!horOcc A y) (horChildCount k A z)) 0 : ℝ) -
          (phi.getD (horStateIdx hk A z) 0 : ℝ))))]
    refine Finset.sum_subset (Finset.filter_subset _ S) fun z hz hnot ↦ ?_
    have hy : treeHorParent hk z ∉ S₀ := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hz, h⟩)
    rw [flipRate_eq_zero_of_notMem_horSupport hk rate hy, zero_mul]
  -- 4. Directed-edge telescoping flux identity on S
  have hflux : ∑ z ∈ S, r ^ treeHorHeight z *
        (((horChildCount k A z : ℕ) : ℝ) * (u1.getD (horStateIdx hk A z) 0 : ℝ) +
          ((k - horChildCount k A z : ℕ) : ℝ) * (u0.getD (horStateIdx hk A z) 0 : ℝ)) =
      ∑ z ∈ S, r ^ treeHorHeight (treeHorParent hk z) *
        (if z ∈ A then (u1.getD (horStateIdx hk A (treeHorParent hk z)) 0 : ℝ)
         else (u0.getD (horStateIdx hk A (treeHorParent hk z)) 0 : ℝ)) := by
    have hL : ∑ z ∈ S, r ^ treeHorHeight z *
          (((horChildCount k A z : ℕ) : ℝ) * (u1.getD (horStateIdx hk A z) 0 : ℝ) +
            ((k - horChildCount k A z : ℕ) : ℝ) * (u0.getD (horStateIdx hk A z) 0 : ℝ)) =
        ∑ w ∈ S₀, r ^ treeHorHeight w *
          (((horChildCount k A w : ℕ) : ℝ) * (u1.getD (horStateIdx hk A w) 0 : ℝ) +
            ((k - horChildCount k A w : ℕ) : ℝ) * (u0.getD (horStateIdx hk A w) 0 : ℝ)) := by
      symm
      refine Finset.sum_subset hS₀_sub fun z _ hz ↦ ?_
      rw [horStateIdx_eq_zero_of_notMem_horSupport hk hz, hu10, hu00]
      simp
    have hsplit (w : RegularTreeBranch k) :
        r ^ treeHorHeight w *
          (((horChildCount k A w : ℕ) : ℝ) * (u1.getD (horStateIdx hk A w) 0 : ℝ) +
            ((k - horChildCount k A w : ℕ) : ℝ) * (u0.getD (horStateIdx hk A w) 0 : ℝ)) =
        ∑ c : Fin k, r ^ treeHorHeight w *
          (if treeHorChild w c ∈ A then (u1.getD (horStateIdx hk A w) 0 : ℝ)
           else (u0.getD (horStateIdx hk A w) 0 : ℝ)) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcard_not : (Finset.univ.filter fun c : Fin k ↦ treeHorChild w c ∉ A).card =
          k - horChildCount k A w := by
        have hpart := (Finset.univ : Finset (Fin k)).card_filter_add_card_filter_not
          (fun c : Fin k ↦ treeHorChild w c ∈ A)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        dsimp only [horChildCount]
        omega
      rw [hcard_not]
      rfl
    rw [hL]
    simp_rw [hsplit]
    rw [sum_horChild_eq_sum_parent_filter hk hch_mem (fun y z ↦
      r ^ treeHorHeight y * (if z ∈ A then (u1.getD (horStateIdx hk A y) 0 : ℝ)
        else (u0.getD (horStateIdx hk A y) 0 : ℝ)))]
    refine Finset.sum_subset (Finset.filter_subset _ S) fun z hz hnot ↦ ?_
    have hy : treeHorParent hk z ∉ S₀ := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hz, h⟩)
    rw [horStateIdx_eq_zero_of_notMem_horSupport hk hy, hu10, hu00]
    simp
  rw [hloc, hpar_cr, hch_cr]
  have hzero : (∑ z ∈ S, r ^ treeHorHeight z *
        (((horChildCount k A z : ℕ) : ℝ) * (u1.getD (horStateIdx hk A z) 0 : ℝ) +
          ((k - horChildCount k A z : ℕ) : ℝ) * (u0.getD (horStateIdx hk A z) 0 : ℝ))) -
      (∑ z ∈ S, r ^ treeHorHeight (treeHorParent hk z) *
        (if z ∈ A then (u1.getD (horStateIdx hk A (treeHorParent hk z)) 0 : ℝ)
         else (u0.getD (horStateIdx hk A (treeHorParent hk z)) 0 : ℝ))) = 0 :=
    sub_eq_zero.mpr hflux
  have hcomb :
      (∑ z ∈ S, flipRate hk rate A z * (r ^ treeHorHeight z *
          ((phi.getD (horIdx k (!horOcc A z) (horOcc A (treeHorParent hk z))
              (horChildCount k A z)) 0 : ℝ) -
            (phi.getD (horStateIdx hk A z) 0 : ℝ)))) +
      (∑ z ∈ S, flipRate hk rate A z * (r ^ treeHorHeight (treeHorParent hk z) *
          ((phi.getD (horIdx k (horOcc A (treeHorParent hk z))
              (horOcc A (treeHorParent hk (treeHorParent hk z)))
              (if z ∈ A then horChildCount k A (treeHorParent hk z) - 1
               else horChildCount k A (treeHorParent hk z) + 1)) 0 : ℝ) -
            (phi.getD (horStateIdx hk A (treeHorParent hk z)) 0 : ℝ)))) +
      (∑ z ∈ S, flipRate hk rate A (treeHorParent hk z) * (r ^ treeHorHeight z *
          ((phi.getD (horIdx k (horOcc A z) (!horOcc A (treeHorParent hk z))
              (horChildCount k A z)) 0 : ℝ) -
            (phi.getD (horStateIdx hk A z) 0 : ℝ)))) =
      (∑ z ∈ S, flipRate hk rate A z * (r ^ treeHorHeight z *
          ((phi.getD (horIdx k (!horOcc A z) (horOcc A (treeHorParent hk z))
              (horChildCount k A z)) 0 : ℝ) -
            (phi.getD (horStateIdx hk A z) 0 : ℝ)))) +
      (∑ z ∈ S, flipRate hk rate A z * (r ^ treeHorHeight (treeHorParent hk z) *
          ((phi.getD (horIdx k (horOcc A (treeHorParent hk z))
              (horOcc A (treeHorParent hk (treeHorParent hk z)))
              (if z ∈ A then horChildCount k A (treeHorParent hk z) - 1
               else horChildCount k A (treeHorParent hk z) + 1)) 0 : ℝ) -
            (phi.getD (horStateIdx hk A (treeHorParent hk z)) 0 : ℝ)))) +
      (∑ z ∈ S, flipRate hk rate A (treeHorParent hk z) * (r ^ treeHorHeight z *
          ((phi.getD (horIdx k (horOcc A z) (!horOcc A (treeHorParent hk z))
              (horChildCount k A z)) 0 : ℝ) -
            (phi.getD (horStateIdx hk A z) 0 : ℝ)))) +
      ((∑ z ∈ S, r ^ treeHorHeight z *
          (((horChildCount k A z : ℕ) : ℝ) * (u1.getD (horStateIdx hk A z) 0 : ℝ) +
            ((k - horChildCount k A z : ℕ) : ℝ) * (u0.getD (horStateIdx hk A z) 0 : ℝ))) -
        (∑ z ∈ S, r ^ treeHorHeight (treeHorParent hk z) *
          (if z ∈ A then (u1.getD (horStateIdx hk A (treeHorParent hk z)) 0 : ℝ)
           else (u0.getD (horStateIdx hk A (treeHorParent hk z)) 0 : ℝ)))) := by
    rw [hzero, add_zero]
  rw [hcomb, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr (M := ℝ) rfl fun z _ ↦ ?_
  dsimp only
  have hr_eq : r ^ treeHorHeight z = r * r ^ treeHorHeight (treeHorParent hk z) := by
    rw [treeHorHeight_treeHorParent, ← zpow_one_add₀ hr0.ne']
    congr 1; omega
  rw [hr_eq]
  ring

private lemma cell_eq_horCellLhs_div {k : ℕ} (hk : 1 ≤ k)
    {lN lD rhoN rhoD dD : ℤ} (hlD : (0 : ℝ) < (lD : ℝ))
    (hrhoD : (0 : ℝ) < (rhoD : ℝ)) (hdD : (0 : ℝ) < (dD : ℝ))
    (phi u1 u0 : List ℤ) (A : Finset (RegularTreeBranch k)) (z : RegularTreeBranch k) :
    let rate : ℝ := (lN : ℝ) / (lD : ℝ)
    let r : ℝ := (rhoN : ℝ) / (rhoD : ℝ)
    let y := treeHorParent hk z
    let sz := horStateIdx hk A z
    let sy := horStateIdx hk A y
    let cz := horChildCount k A z
    let az := horOcc A z
    let pz := horOcc A y
    let ay := pz
    let py := horOcc A (treeHorParent hk y)
    let cy := horChildCount k A y
    r * (flipRate hk rate A z *
          ((phi.getD (horIdx k (!az) pz cz) 0 : ℝ) - (phi.getD sz 0 : ℝ)) +
        ((cz : ℝ) * (u1.getD sz 0 : ℝ) + ((k - cz : ℕ) : ℝ) * (u0.getD sz 0 : ℝ)) +
        flipRate hk rate A y *
          ((phi.getD (horIdx k az (!ay) cz) 0 : ℝ) - (phi.getD sz 0 : ℝ))) +
    (flipRate hk rate A z *
      ((phi.getD (horIdx k ay py (if z ∈ A then cy - 1 else cy + 1)) 0 : ℝ) -
        (phi.getD sy 0 : ℝ)) -
      (if z ∈ A then (u1.getD sy 0 : ℝ) else (u0.getD sy 0 : ℝ))) =
    ((horCellLhs k lN lD rhoN rhoD dD phi u1 u0 az pz cz py cy : ℤ) : ℝ) /
      ((dD : ℝ) * (lD : ℝ) * (rhoD : ℝ)) := by
  intro rate r y sz sy cz az pz ay py cy
  have hden : ((dD : ℝ) * (lD : ℝ) * (rhoD : ℝ)) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  by_cases hz : z ∈ A <;> by_cases hy : treeHorParent hk z ∈ A
  · simp only [horCellLhs, az, pz, ay, py, sz, sy, cz, cy, horStateIdx, horOcc, flipRate, y,
      hz, hy, ↓reduceIte, Bool.not_true, r]
    push_cast
    field_simp [hlD.ne', hrhoD.ne', hdD.ne']
  · by_cases hpy : treeHorParent hk (treeHorParent hk z) ∈ A <;>
    · simp only [horCellLhs, az, pz, ay, py, sz, sy, cz, cy, horStateIdx, horOcc, flipRate,
        horInfCount, y, hz, hy, hpy, ↓reduceIte, Bool.not_true, Bool.not_false, rate, r]
      push_cast
      field_simp [hlD.ne', hrhoD.ne', hdD.ne']
  · simp only [horCellLhs, az, pz, ay, py, sz, sy, cz, cy, horStateIdx, horOcc, flipRate,
      horInfCount, y, hz, hy, ↓reduceIte, Bool.not_true, Bool.not_false, rate, r]
    push_cast
    field_simp [hlD.ne', hrhoD.ne', hdD.ne']
  · by_cases hpy : treeHorParent hk (treeHorParent hk z) ∈ A <;>
    · simp only [horCellLhs, az, pz, ay, py, sz, sy, cz, cy, horStateIdx, horOcc, flipRate,
        horInfCount, y, hz, hy, hpy, ↓reduceIte, Bool.not_false, rate, r]
      push_cast
      field_simp [hlD.ne', hrhoD.ne', hdD.ne']

private lemma le_contactStrongCritRate_of_checkHorCert {k : ℕ} (hk : 2 ≤ k)
    {lN lD rhoN rhoD dN dD D : ℤ}
    (hlN : (0 : ℤ) < lN) (hlD : (0 : ℤ) < lD)
    (hrhoN : (0 : ℤ) < rhoN) (hrhoD : (0 : ℤ) < rhoD) (hrho_le : rhoN ≤ rhoD)
    (hdN : (0 : ℤ) < dN) (hdD : (0 : ℤ) < dD) (hD : (0 : ℤ) < D)
    {phi u1 u0 : List ℤ}
    (hcert : checkHorCert k true lN lD rhoN rhoD dN dD D phi u1 u0 = true) :
    ENNReal.ofReal ((lN : ℝ) / (lD : ℝ)) ≤
      contactStrongCritRate (regularTreeBranchGraph k) .base := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hphi0, hu10, hu00, hnn, hmin, hcell⟩ := checkHorCert_upper_spec hcert
  let rate : ℝ := (lN : ℝ) / (lD : ℝ)
  let r : ℝ := (rhoN : ℝ) / (rhoD : ℝ)
  let δ : ℝ := (dN : ℝ) / (dD : ℝ)
  have hlN' : (0 : ℝ) < (lN : ℝ) := by exact_mod_cast hlN
  have hlD' : (0 : ℝ) < (lD : ℝ) := by exact_mod_cast hlD
  have hrhoN' : (0 : ℝ) < (rhoN : ℝ) := by exact_mod_cast hrhoN
  have hrhoD' : (0 : ℝ) < (rhoD : ℝ) := by exact_mod_cast hrhoD
  have hdN' : (0 : ℝ) < (dN : ℝ) := by exact_mod_cast hdN
  have hdD' : (0 : ℝ) < (dD : ℝ) := by exact_mod_cast hdD
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hrate : 0 < rate := div_pos hlN' hlD'
  have hr0 : 0 < r := div_pos hrhoN' hrhoD'
  have hr1 : r ≤ 1 := (div_le_one hrhoD').mpr (by exact_mod_cast hrho_le)
  have hδ : 0 < δ := div_pos hdN' hdD'
  let B : ℝ := ((phi.map Int.natAbs).sum : ℝ)
  let M : ℝ := 2 * B * ((k + 2 : ℕ) : ℝ) * r⁻¹ ^ 2
  have hB_nn : 0 ≤ B := Nat.cast_nonneg _
  have hM : 0 ≤ M := by positivity
  refine le_contactStrongCritRate_of_treeInfGen_le hk hrate hr0 hr1 hδ hD' hM
    (horWeight hk1 r phi) ?_ ?_ ?_ ?_
  · intro A
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg (zpow_nonneg hr0.le _) (by exact_mod_cast hnn (horStateIdx hk1 A x))
  · intro A hbase
    have hmem : RegularTreeBranch.base ∈ horSupport k A := subset_horSupport A hbase
    have hle := Finset.single_le_sum
      (f := fun x ↦ r ^ treeHorHeight x * (phi.getD (horStateIdx hk1 A x) 0 : ℝ))
      (fun x _ ↦ mul_nonneg (zpow_nonneg hr0.le _) (by exact_mod_cast hnn _)) hmem
    rw [treeHorHeight_base, zpow_zero, one_mul] at hle
    have hocc : horOcc A .base = true := by simp [horOcc, hbase]
    have hmin_base : D ≤ phi.getD (horStateIdx hk1 A .base) 0 := by
      dsimp only [horStateIdx]
      rw [hocc]
      exact hmin _ _ (horChildCount_le k A .base)
    exact (by exact_mod_cast hmin_base : (D : ℝ) ≤ _).trans hle
  · intro A u v _ hadj
    exact abs_horWeight_insert_sub_le hk1 hr0 hr1 hphi0 A hadj
  · intro A
    rw [treeInfGen_horWeight_eq_sum_cell hk1 hr0 hphi0 hu10 hu00 A]
    have hsub : horSupport k A ⊆ horSupport k (horSupport k A) := subset_horSupport _
    rw [horWeight_eq_sum_of_subset hk1 r hphi0 hsub, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    dsimp only
    rw [cell_eq_horCellLhs_div hk1 hlD' hrhoD' hdD' phi u1 u0 A z]
    have hcz : horChildCount k A z ≤ k := horChildCount_le k A z
    have hcy : horChildCount k A (treeHorParent hk1 z) ≤ k := horChildCount_le k A _
    have hpos : horOcc A z = true → 0 < horChildCount k A (treeHorParent hk1 z) := by
      intro hz
      have hzA : z ∈ A := by
        by_contra h; simp [horOcc, h] at hz
      exact horChildCount_pos_of_child_mem hk1 rfl hzA
    have hlt : horOcc A z = false → horChildCount k A (treeHorParent hk1 z) < k := by
      intro hz
      have hzA : z ∉ A := by
        intro h; simp [horOcc, h] at hz
      exact horChildCount_lt_of_child_notMem hk1 rfl hzA
    have hcellZ := hcell (horOcc A z) (horOcc A (treeHorParent hk1 z)) (horChildCount k A z)
      (horOcc A (treeHorParent hk1 (treeHorParent hk1 z)))
      (horChildCount k A (treeHorParent hk1 z)) hcz hcy hpos hlt
    have hcellR : ((horCellLhs k lN lD rhoN rhoD dD phi u1 u0 (horOcc A z)
        (horOcc A (treeHorParent hk1 z)) (horChildCount k A z)
        (horOcc A (treeHorParent hk1 (treeHorParent hk1 z)))
        (horChildCount k A (treeHorParent hk1 z)) : ℤ) : ℝ) ≤
        -((dN : ℝ) * (lD : ℝ) * (rhoN : ℝ) * (phi.getD (horStateIdx hk1 A z) 0 : ℝ)) := by
      have hcast : ((horCellLhs k lN lD rhoN rhoD dD phi u1 u0 (horOcc A z)
          (horOcc A (treeHorParent hk1 z)) (horChildCount k A z)
          (horOcc A (treeHorParent hk1 (treeHorParent hk1 z)))
          (horChildCount k A (treeHorParent hk1 z)) : ℤ) : ℝ) ≤
          ((-dN * lD * rhoN * phi.getD (horIdx k (horOcc A z) (horOcc A (treeHorParent hk1 z))
            (horChildCount k A z)) 0 : ℤ) : ℝ) := by
        exact_mod_cast hcellZ
      push_cast at hcast
      change _ ≤ -((dN : ℝ) * (lD : ℝ) * (rhoN : ℝ) *
        (phi.getD (horIdx k (horOcc A z) (horOcc A (treeHorParent hk1 z))
          (horChildCount k A z)) 0 : ℝ))
      linarith
    have hden_pos : (0 : ℝ) < (dD : ℝ) * (lD : ℝ) * (rhoD : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hcellR hden_pos.le
    have hmul := mul_le_mul_of_nonneg_left hdiv
      (zpow_nonneg hr0.le (treeHorHeight (treeHorParent hk1 z)))
    refine hmul.trans ?_
    have hr_eq : r ^ treeHorHeight z = r * r ^ treeHorHeight (treeHorParent hk1 z) := by
      rw [treeHorHeight_treeHorParent, ← zpow_one_add₀ hr0.ne']
      congr 1; omega
    rw [hr_eq]
    dsimp only [δ, r]
    have heq : r ^ treeHorHeight (treeHorParent hk1 z) *
        (-((dN : ℝ) * (lD : ℝ) * (rhoN : ℝ) * (phi.getD (horStateIdx hk1 A z) 0 : ℝ)) /
          ((dD : ℝ) * (lD : ℝ) * (rhoD : ℝ))) =
        -((dN : ℝ) / (dD : ℝ)) *
          ((rhoN : ℝ) / (rhoD : ℝ) * r ^ treeHorHeight (treeHorParent hk1 z) *
            (phi.getD (horStateIdx hk1 A z) 0 : ℝ)) := by
      field_simp [hlD'.ne', hrhoD'.ne', hdD'.ne']
    exact heq.le

private lemma contactCritRate_le_of_checkHorCert {k : ℕ} (hk : 1 ≤ k)
    {lN lD dN dD D : ℤ}
    (hlN : (0 : ℤ) < lN) (hlD : (0 : ℤ) < lD)
    (hdN : (0 : ℤ) < dN) (hdD : (0 : ℤ) < dD) (hD : (0 : ℤ) < D)
    {phi u1 u0 : List ℤ}
    (hcert : checkHorCert k false lN lD 1 1 dN dD D phi u1 u0 = true) :
    contactCritRate (regularTreeBranchGraph k) .base ≤
      ENNReal.ofReal ((lN : ℝ) / (lD : ℝ)) := by
  obtain ⟨hphi0, hu10, hu00, hnn, hmin, hcell⟩ := checkHorCert_lower_spec hcert
  let rate : ℝ := (lN : ℝ) / (lD : ℝ)
  let δ : ℝ := ((dN : ℝ) / (dD : ℝ)) * (D : ℝ)
  have hlN' : (0 : ℝ) < (lN : ℝ) := by exact_mod_cast hlN
  have hlD' : (0 : ℝ) < (lD : ℝ) := by exact_mod_cast hlD
  have hdN' : (0 : ℝ) < (dN : ℝ) := by exact_mod_cast hdN
  have hdD' : (0 : ℝ) < (dD : ℝ) := by exact_mod_cast hdD
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hrate : 0 < rate := div_pos hlN' hlD'
  have hδ : 0 < δ := by positivity
  let B : ℝ := ((phi.map Int.natAbs).sum : ℝ)
  let M : ℝ := 2 * B * ((k + 2 : ℕ) : ℝ)
  have hB_nn : 0 ≤ B := Nat.cast_nonneg _
  have hM : 0 ≤ M := by positivity
  have hflip_bound (A : Finset (RegularTreeBranch k)) (w : RegularTreeBranch k) :
      |horWeight hk 1 phi (flipSet A w) - horWeight hk 1 phi A| ≤ M := by
    have h := abs_horWeight_flip_sub_le hk one_pos hphi0 A w
    simp only [one_zpow] at h
    dsimp only [M]
    push_cast
    linarith
  refine contactCritRate_le_of_treeInfGen_ge (k := k) hrate hδ hD' hM
    (horWeight hk 1 phi) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [horWeight, horSupport_empty]
  · intro A
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg (zpow_nonneg zero_le_one _) (by exact_mod_cast hnn (horStateIdx hk A x))
  · have hmem : RegularTreeBranch.base ∈ horSupport k {.base} :=
      subset_horSupport _ (Finset.mem_singleton_self _)
    have hle := Finset.single_le_sum
      (f := fun x ↦ (1 : ℝ) ^ treeHorHeight x * (phi.getD (horStateIdx hk {.base} x) 0 : ℝ))
      (fun x _ ↦ mul_nonneg (zpow_nonneg zero_le_one _) (by exact_mod_cast hnn _)) hmem
    rw [one_zpow, one_mul] at hle
    have hidx : horStateIdx hk {.base} .base = horIdx k true false 0 := by
      have hp : treeHorParent hk .base ∉ ({.base} : Finset (RegularTreeBranch k)) := by
        simp [treeHorParent_ne_self hk .base]
      have hc : horChildCount k {.base} .base = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ hmem ↦ ?_)
        exact treeHorChild_ne_self .base c (Finset.mem_singleton.mp hmem)
      simp [horStateIdx, horOcc, hp, hc]
    rw [hidx] at hle
    exact (by exact_mod_cast hmin : (D : ℝ) ≤ _).trans hle
  · intro A u
    by_cases hu : u ∈ A
    · have hflip : A.erase u = flipSet A u := by simp [flipSet, hu]
      rw [hflip]; exact hflip_bound A u
    · rw [Finset.erase_eq_of_notMem hu, sub_self, abs_zero]; exact hM
  · intro A v
    by_cases hv : v ∈ A
    · rw [Finset.insert_eq_of_mem hv, sub_self, abs_zero]; exact hM
    · have hflip : insert v A = flipSet A v := by simp [flipSet, hv]
      rw [hflip]; exact hflip_bound A v
  · intro A
    rw [treeInfGen_horWeight_eq_sum_cell hk one_pos hphi0 hu10 hu00 A]
    have hA_sub : A ⊆ horSupport k (horSupport k A) :=
      (subset_horSupport A).trans (subset_horSupport _)
    have hcard_sum : δ * (A.card : ℝ) =
        ∑ z ∈ horSupport k (horSupport k A), if z ∈ A then δ else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA_sub, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    rw [hcard_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    dsimp only
    rw [one_zpow, one_mul]
    have h1 : (1 : ℝ) = ((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) := by norm_num
    conv_rhs =>
      rw [show (1 : ℝ) * _ = ((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) * _ from by rw [h1]]
    rw [cell_eq_horCellLhs_div hk hlD' (by norm_num : (0 : ℝ) < ((1 : ℤ) : ℝ)) hdD' phi u1 u0 A z]
    have hcz : horChildCount k A z ≤ k := horChildCount_le k A z
    have hcy : horChildCount k A (treeHorParent hk z) ≤ k := horChildCount_le k A _
    have hpos : horOcc A z = true → 0 < horChildCount k A (treeHorParent hk z) := by
      intro hz
      have hzA : z ∈ A := by
        by_contra h; simp [horOcc, h] at hz
      exact horChildCount_pos_of_child_mem hk rfl hzA
    have hlt : horOcc A z = false → horChildCount k A (treeHorParent hk z) < k := by
      intro hz
      have hzA : z ∉ A := by
        intro h; simp [horOcc, h] at hz
      exact horChildCount_lt_of_child_notMem hk rfl hzA
    have hcellZ := hcell (horOcc A z) (horOcc A (treeHorParent hk z)) (horChildCount k A z)
      (horOcc A (treeHorParent hk (treeHorParent hk z)))
      (horChildCount k A (treeHorParent hk z)) hcz hcy hpos hlt
    have hcellR : ((dN * lD * 1 * (if horOcc A z then D else 0) : ℤ) : ℝ) ≤
        ((horCellLhs k lN lD 1 1 dD phi u1 u0 (horOcc A z)
          (horOcc A (treeHorParent hk z)) (horChildCount k A z)
          (horOcc A (treeHorParent hk (treeHorParent hk z)))
          (horChildCount k A (treeHorParent hk z)) : ℤ) : ℝ) := by
      exact_mod_cast hcellZ
    have hden_pos : (0 : ℝ) < (dD : ℝ) * (lD : ℝ) * ((1 : ℤ) : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hcellR hden_pos.le
    refine le_trans ?_ hdiv
    by_cases hz : z ∈ A
    · simp only [hz, ↓reduceIte, horOcc, Int.cast_mul, Int.cast_one, mul_one, δ]
      have heq : (dN : ℝ) / (dD : ℝ) * (D : ℝ) =
          (dN : ℝ) * (lD : ℝ) * (D : ℝ) / ((dD : ℝ) * (lD : ℝ)) := by
        field_simp [hlD'.ne', hdD'.ne']
      exact heq.le
    · simp [hz, horOcc]

end HorocycleFunctional

/-! ### Verified integer certificates for $k \in \{2, 3, 4, 5\}$ -/

section SmallDegreeCertificates

-- k = 2: rho = 7/10, l1 = 119/200, l2 = 121/200, delta = 1/2000, D1 = 1000, D2 = 1000
private def cert2Phi1 : List ℤ :=
  [0, 526, 430, 1147, 1133, 831,
   1612, 1909, 2066, 1467, 1654, 1763]

private def cert2U1_1 : List ℤ := [0, -1077, -548, 0, -628, -491, 0, 559, 697, 0, 667, 748]

private def cert2U0_1 : List ℤ := [0, 675, 0, 682, 958, 0, 581, 496, 0, 518, 465, 0]

private def cert2Phi2 : List ℤ := [0, 441, 375, 801, 614, 135, 1890, 1617, 1230, 1918, 1502, 1009]

private def cert2U1_2 : List ℤ := [0, -1434, -914, 0, -794, -403, 0, -332, -217, 0, -189, -111]

private def cert2U0_2 : List ℤ := [0, 340, 0, 340, 683, 0, 225, 155, 0, 138, 92, 0]

private lemma cert2_lower_ok :
    checkHorCert 2 false 119 200 1 1 1 2000 1000 cert2Phi1 cert2U1_1 cert2U0_1 = true := by
  decide

private lemma cert2_upper_ok :
    checkHorCert 2 true 121 200 7 10 1 2000 1000 cert2Phi2 cert2U1_2 cert2U0_2 = true := by
  decide

-- k = 3: rho = 29/50, l1 = 39/100, l2 = 43/100, delta = 1/500, D1 = 1000, D2 = 100
private def cert3Phi1 : List ℤ :=
  [0, 299, 332, 108, 408, 492, 407, 249,
   1136, 1216, 1216, 1085, 1083, 1114, 1090, 1000]

private def cert3U1_1 : List ℤ :=
  [0, -464, -234, -121, 0, -269, -140, -106,
   0, 246, 321, 433, 0, 294, 349, 408]

private def cert3U0_1 : List ℤ :=
  [0, 118, 102, 0, 158, 187, 209, 0,
   347, 310, 228, 0, 334, 303, 258, 0]

private def cert3Phi2 : List ℤ :=
  [0, 47, 57, 41, 111, 107, 75, 47,
   196, 176, 149, 117, 211, 180, 143, 105]

private def cert3U1_2 : List ℤ :=
  [0, -149, -107, -75, 0, -93, -60, -36,
   0, -50, -42, -34, 0, -38, -31, -28]

private def cert3U0_2 : List ℤ := [0, 29, 60, 0, 28, 58, 88, 0, 2, -1, -2, 0, -3, -5, -4, 0]

private lemma cert3_lower_ok :
    checkHorCert 3 false 39 100 1 1 1 500 1000 cert3Phi1 cert3U1_1 cert3U0_1 = true := by
  decide

private lemma cert3_upper_ok :
    checkHorCert 3 true 43 100 29 50 1 500 100 cert3Phi2 cert3U1_2 cert3U0_2 = true := by
  decide

-- k = 4: rho = 1/2, l1 = 7/25, l2 = 33/100, delta = 1/500, D1 = 100, D2 = 100
private def cert4Phi1 : List ℤ :=
  [0, 28, 37, 24, 4, 47, 61, 57, 28, 1,
   119, 127, 129, 124, 111, 118, 123, 121, 111, 100]

private def cert4U1_1 : List ℤ :=
  [0, -48, -31, -11, -6, 0, -36, -19, -1, -11,
   0, 16, 22, 27, 35, 0, 20, 26, 32, 31]

private def cert4U0_1 : List ℤ :=
  [0, 10, 17, 19, 0, 13, 21, 19, 16, 0,
   26, 23, 20, 14, 0, 25, 22, 18, 14, 0]

private def cert4Phi2 : List ℤ :=
  [0, 18, 26, 22, 21, 40, 42, 32, 17, 22,
   151, 139, 127, 113, 101, 141, 127, 111, 100, 100]

private def cert4U1_2 : List ℤ :=
  [0, -75, -66, -54, -42, 0, -59, -48, -43, -36,
   0, -17, -16, -14, -13, 0, -14, -12, -14, -8]

private def cert4U0_2 : List ℤ :=
  [0, 7, 17, 25, 0, 7, 16, 25, 33, 0,
   8, 7, 8, 11, 0, 7, 7, 10, 39, 0]

private lemma cert4_lower_ok :
    checkHorCert 4 false 7 25 1 1 1 500 100 cert4Phi1 cert4U1_1 cert4U0_1 = true := by
  decide

private lemma cert4_upper_ok :
    checkHorCert 4 true 33 100 1 2 1 500 100 cert4Phi2 cert4U1_2 cert4U0_2 = true := by
  decide

-- k = 5: rho = 9/20, l1 = 23/100, l2 = 7/25, delta = 1/500, D1 = 100, D2 = 1000
private def cert5Phi1 : List ℤ :=
  [0, 58, 64, 41, 39, 0, 71, 102, 94, 31, 13, 1,
   118, 148, 159, 139, 118, 122, 130, 153, 156, 114, 115, 118]

private def cert5U1_1 : List ℤ :=
  [0, -39, -9, -4, 7, -5, 0, -12, 11, -20, 28, -10,
   0, 21, 41, 66, 75, 40, 0, 32, 48, 78, 51, 50]

private def cert5U0_1 : List ℤ :=
  [0, 8, 16, 32, 11, 0, 16, 21, 22, 29, 43, 0,
   28, 23, 14, 13, 19, 0, 26, 21, 9, 18, 16, 0]

private def cert5Phi2 : List ℤ :=
  [0, 122, 189, 168, 122, 244, 418, 440, 358, 221, 285, 186,
   1431, 1334, 1237, 1134, 1043, 1019, 1330, 1215, 1095, 1000, 1000, 1000]

private def cert5U1_2 : List ℤ :=
  [0, -670, -611, -524, -440, -389, 0, -557, -464, -407, -534, -287,
   0, -162, -162, -148, -152, -203, 0, -143, -131, -133, -179, -60]

private def cert5U0_2 : List ℤ :=
  [0, 56, 136, 208, 269, 0, 53, 133, 201, 273, 320, 0,
   33, 31, 39, 64, 175, 0, 25, 29, 52, 139, 503, 0]

private lemma cert5_lower_ok :
    checkHorCert 5 false 23 100 1 1 1 500 100 cert5Phi1 cert5U1_1 cert5U0_1 = true := by
  decide

private lemma cert5_upper_ok :
    checkHorCert 5 true 7 25 9 20 1 500 1000 cert5Phi2 cert5U1_2 cert5U0_2 = true := by
  decide

end SmallDegreeCertificates

/-! ### Strict separation for all $k \ge 2$ and full five-part assembly -/

public section TwoPhaseMain

/-- **Strict separation (C1)**: on `regularTreeBranchGraph k` ($k \ge 2$), the weak critical rate
is strictly smaller than the strong critical rate. -/
theorem contactCritRate_lt_contactStrongCritRate_regularTreeBranchGraph {k : ℕ} (hk : 2 ≤ k) :
    contactCritRate (regularTreeBranchGraph k) .base <
      contactStrongCritRate (regularTreeBranchGraph k) .base := by
  by_cases h6 : 6 ≤ k
  · exact contactCritRate_lt_contactStrongCritRate_of_six_le h6
  · have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have h1 := contactCritRate_le_of_checkHorCert (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2_lower_ok
      have h2 := le_contactStrongCritRate_of_checkHorCert (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert2_upper_ok
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) h2)
    · have h1 := contactCritRate_le_of_checkHorCert (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert3_lower_ok
      have h2 := le_contactStrongCritRate_of_checkHorCert (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert3_upper_ok
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) h2)
    · have h1 := contactCritRate_le_of_checkHorCert (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert4_lower_ok
      have h2 := le_contactStrongCritRate_of_checkHorCert (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert4_upper_ok
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) h2)
    · have h1 := contactCritRate_le_of_checkHorCert (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert5_lower_ok
      have h2 := le_contactStrongCritRate_of_checkHorCert (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert5_upper_ok
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) h2)

/-- Complete proof under standard Lean axioms of all five parts of the
Pemantle–Liggett–Stacey–Zhang (1992, 1996)
regular-tree two-phase-transition theorem on `SimpleGraph.regularTreeGraph d` ($d \ge 3$). -/
theorem pemantleLiggettStaceyZhang_regularTree_twoPhaseTransitions_proof {d : ℕ} (hd : 3 ≤ d) :
    let o := regularTreeRoot d
    let T := regularTreeGraph d
    contactCritRate T o < contactStrongCritRate T o ∧
    contactStrongCritRate T o < ⊤ ∧
    (∀ rate : ℝ, ENNReal.ofReal rate ≤ contactCritRate T o →
      (contactGraphicalMeasure (RegularTreeVertex d)).real
        (globalSurvivalEvent T rate {o}) = 0) ∧
    (∀ rate : ℝ, contactCritRate T o < ENNReal.ofReal rate →
      ENNReal.ofReal rate ≤ contactStrongCritRate T o →
      contactLocalTheta T rate {o} o = 0) ∧
    (∀ rate : ℝ, contactStrongCritRate T o < ENNReal.ofReal rate →
      ((contactGraphicalMeasure (RegularTreeVertex d))[|globalSurvivalEvent T rate {o}]).real
        (localSurvivalEvent T rate {o} o) = 1) := by
  cases d with
  | zero => omega
  | succ k =>
    have hk : 2 ≤ k := by omega
    refine ⟨contactCritRate_lt_contactStrongCritRate_regularTreeBranchGraph hk,
      contactStrongCritRate_regularTreeGraph_lt_top_of_two_le (by omega),
      fun rate hle ↦ globalSurvivalEvent_regularTreeBranchGraph_eq_zero_of_le hk hle,
      fun rate _ hle ↦ contactLocalTheta_regularTreeBranchGraph_eq_zero_of_le hk hle,
      fun rate hlt ↦ cond_localSurvivalEvent_regularTreeBranchGraph_eq_one hk hlt⟩

end TwoPhaseMain

end ProbabilityTheory
