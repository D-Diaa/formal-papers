/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinGetzler

/-!
# Spin Getzler Symbol Calculus and Conjugated Laplacian Rescaling

Builds the `Finset`-indexed Clifford coefficient calculus (`spinMaskOfFinset`,
`spinCliffCoeff_spinClifford_mul`), the complex scalar polynomial symbol `spinPolySymbol`, the
smooth Getzler symbol predicate `HasSpinGetzlerSymbol`, the synchronous connection 1-form Clifford
expansion, and the main Getzler rescaling theorem `hasSpinGetzlerSymbol_spinConjLaplacianEnd`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Finset MeasureTheory Module Set
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

open TauCeti PaperLib

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinClifford spinCliffordMask
  spinCliffordMask_def)

/-! ### 1. `Finset`-indexed Clifford masks and left multiplication identities -/

section FinsetCliffordMask

/-- Boolean mask corresponding to a `Finset (Fin n)`. -/
def spinMaskOfFinset {n : ℕ} (I : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ decide (i ∈ I)

/-- Support `Finset` of a boolean mask `Fin n → Bool`. -/
def spinFinsetOfMask {n : ℕ} (f : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ f i = true

/-- Equivalence between `Finset (Fin n)` and boolean masks `Fin n → Bool`. -/
def spinMaskEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun := spinMaskOfFinset
  invFun := spinFinsetOfMask
  left_inv I := by
    ext i
    simp [spinMaskOfFinset, spinFinsetOfMask]
  right_inv f := by
    ext i
    simp [spinMaskOfFinset, spinFinsetOfMask]

@[simp]
theorem spinMaskOfFinset_empty (n : ℕ) :
    spinMaskOfFinset (∅ : Finset (Fin n)) = fun _ ↦ false := by
  ext i
  simp [spinMaskOfFinset]

@[simp]
theorem spinMaskOfFinset_univ (n : ℕ) :
    spinMaskOfFinset (Finset.univ : Finset (Fin n)) = fun _ ↦ true := by
  ext i
  simp [spinMaskOfFinset]

@[simp]
theorem spinMaskOfFinset_injective {n : ℕ} {I J : Finset (Fin n)} :
    spinMaskOfFinset I = spinMaskOfFinset J ↔ I = J :=
  (spinMaskEquiv n).injective.eq_iff

private lemma signLt_erase_spin {n : ℕ} (i : Fin n) (I : Finset (Fin n)) :
    signLt i (I.erase i) = signLt i I := by
  simp only [signLt_def]
  congr 2
  ext j
  simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, hj⟩, hlt⟩ ↦ ⟨hj, hlt⟩,
    fun ⟨hj, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hj⟩, hlt⟩⟩

private lemma signLt_insert_spin {n : ℕ} (i : Fin n) (I : Finset (Fin n)) :
    signLt i (insert i I) = signLt i I := by
  simp only [signLt_def]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left (ne_of_lt hlt), hlt⟩,
    fun ⟨hj, hlt⟩ ↦ ⟨Or.inr hj, hlt⟩⟩

private lemma sort_pairwise_lt_spin {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp
    fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

private lemma spin_gen_mul_list_prod {n : ℕ} {A : Type*} [Ring A] [Module ℝ A]
    [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]
    (g : Fin n → A)
    (hsq : ∀ i, g i * g i = (-1 : ℝ) • (1 : A))
    (hanti : ∀ {i j}, i ≠ j → g i * g j = -(g j * g i))
    (i : Fin n) : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
      g i * (l.map g).prod =
        if i ∈ l then
          ((-1 : ℝ) * (-1 : ℝ) ^ (l.filter (fun j ↦ decide (j < i))).length) •
            (((l.toFinset.erase i).sort (· ≤ ·)).map g).prod
        else
          ((-1 : ℝ) ^ (l.filter (fun j ↦ decide (j < i))).length) •
            (((insert i l.toFinset).sort (· ≤ ·)).map g).prod := by
  intro l
  induction l with
  | nil =>
    intro _
    simp only [List.not_mem_nil, ↓reduceIte, List.map_nil, List.prod_nil, mul_one,
      List.filter_nil, List.length_nil, pow_zero, one_smul, List.toFinset_nil,
      insert_empty_eq, sort_singleton, List.map_cons, List.prod_cons]
  | cons j t ih =>
    intro hpw
    rw [List.pairwise_cons] at hpw
    have hnd : (j :: t).Nodup :=
      List.pairwise_cons.mpr
        ⟨fun a ha ↦ ne_of_lt (hpw.1 a ha), hpw.2.imp fun h ↦ ne_of_lt h⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hi_not : i ∉ j :: t := by
        simp only [List.mem_cons, not_or]
        exact ⟨ne_of_lt hij, fun ht ↦ lt_asymm hij (hpw.1 i ht)⟩
      have hflt : ((j :: t).filter (fun a ↦ decide (a < i))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp ha with rfl | hat
        · exact hij.le
        · exact (hij.trans (hpw.1 a hat)).le
      have hsort : (insert i (j :: t).toFinset).sort (· ≤ ·) = i :: j :: t := by
        refine sort_eq_of_perm_pairwise ?_ ?_
        · refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨hi_not, hnd⟩)
            (Finset.nodup_toList _)).mpr ?_
          intro x; simp [mem_toList, List.mem_cons]
        · exact List.pairwise_cons.mpr
            ⟨fun a ha ↦ by
              rcases List.mem_cons.mp ha with rfl | hat
              · exact hij.le
              · exact (hij.trans (hpw.1 a hat)).le,
              (List.pairwise_cons.mpr hpw).imp fun h ↦ h.le⟩
      simp only [hi_not, ↓reduceIte, hflt, List.length_nil, pow_zero, one_smul, hsort,
        List.map_cons, List.prod_cons]
    · have hi_mem : i ∈ i :: t := List.mem_cons_self
      have hflt : ((i :: t).filter (fun a ↦ decide (a < i))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp ha with rfl | hat
        · exact le_rfl
        · exact (hpw.1 a hat).le
      have hi_not_t : i ∉ t := fun ht ↦ (lt_irrefl i) (hpw.1 i ht)
      have hsort : ((i :: t).toFinset.erase i).sort (· ≤ ·) = t := by
        refine sort_eq_of_perm_pairwise ?_ (hpw.2.imp fun h ↦ h.le)
        refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mp hnd).2
          (Finset.nodup_toList _)).mpr ?_
        intro x
        simp only [mem_toList, mem_erase, List.mem_toFinset, List.mem_cons]
        exact ⟨fun hx ↦ ⟨fun h ↦ hi_not_t (h ▸ hx), Or.inr hx⟩,
          fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩
      simp only [hi_mem, ↓reduceIte, hflt, hsort, List.length_nil, pow_zero,
        mul_one, List.map_cons, List.prod_cons, ← mul_assoc, hsq, smul_mul_assoc, one_mul]
    · have hij_ne : i ≠ j := ne_of_gt hji
      have hflt : ((j :: t).filter (fun a ↦ decide (a < i))).length =
          (t.filter (fun a ↦ decide (a < i))).length + 1 := by
        simp [hji]
      have hih := ih hpw.2
      have hstep : g i * ((j :: t).map g).prod = -(g j * (g i * (t.map g).prod)) := by
        simp only [List.map_cons, List.prod_cons, ← mul_assoc, hanti hij_ne, neg_mul]
      rw [hstep, hih]
      by_cases hit : i ∈ t
      · have hi_mem : i ∈ j :: t := List.mem_cons_of_mem j hit
        have hpw_er : ((t.toFinset.erase i).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
          Finset.pairwise_sort _ _
        have hsort' : ((j :: t).toFinset.erase i).sort (· ≤ ·) =
            j :: (t.toFinset.erase i).sort (· ≤ ·) := by
          refine sort_eq_of_perm_pairwise ?_ ?_
          · refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr ?_
            · refine List.nodup_cons.mpr ⟨?_, Finset.sort_nodup _ _⟩
              simp only [mem_sort, mem_erase, List.mem_toFinset, not_and]
              intro _ hjt; exact (lt_irrefl j) (hpw.1 j hjt)
            · intro x
              simp only [List.mem_cons, mem_sort, mem_toList, mem_erase, List.mem_toFinset]
              constructor
              · rintro (rfl | ⟨hne, hx⟩)
                · exact ⟨hij_ne.symm, Or.inl rfl⟩
                · exact ⟨hne, Or.inr hx⟩
              · rintro ⟨hne, rfl | hx⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hne, hx⟩
          · exact List.pairwise_cons.mpr ⟨fun a ha ↦ by
              simp only [mem_sort, mem_erase, List.mem_toFinset] at ha
              exact (hpw.1 a ha.2).le, hpw_er⟩
        simp only [hit, hi_mem, ↓reduceIte,
          hflt, hsort', List.map_cons, List.prod_cons, mul_smul_comm, ← neg_smul, pow_succ]
        congr 1; ring
      · have hi_not : i ∉ j :: t := by simp [hij_ne, hit]
        have hpw_ins : ((insert i t.toFinset).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
          Finset.pairwise_sort _ _
        have hsort' : (insert i (j :: t).toFinset).sort (· ≤ ·) =
            j :: (insert i t.toFinset).sort (· ≤ ·) := by
          refine sort_eq_of_perm_pairwise ?_ ?_
          · refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr ?_
            · refine List.nodup_cons.mpr ⟨?_, Finset.sort_nodup _ _⟩
              simp only [mem_sort, Finset.mem_insert, List.mem_toFinset, not_or]
              exact ⟨hij_ne.symm, fun hjt ↦ (lt_irrefl j) (hpw.1 j hjt)⟩
            · intro x
              simp only [List.mem_cons, mem_sort, mem_toList, List.toFinset_cons,
                Finset.mem_insert, List.mem_toFinset]
              tauto
          · exact List.pairwise_cons.mpr ⟨fun a ha ↦ by
              simp only [mem_sort, Finset.mem_insert, List.mem_toFinset] at ha
              rcases ha with rfl | hat
              · exact hji.le
              · exact (hpw.1 a hat).le, hpw_ins⟩
        simp only [hit, hi_not, ↓reduceIte,
          hflt, hsort', List.map_cons, List.prod_cons, mul_smul_comm, ← neg_smul, pow_succ]
        congr 1; ring

private lemma spin_gen_mul_sorted_prod {n : ℕ} {A : Type*} [Ring A] [Module ℝ A]
    [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]
    (g : Fin n → A)
    (hsq : ∀ i, g i * g i = (-1 : ℝ) • (1 : A))
    (hanti : ∀ {i j}, i ≠ j → g i * g j = -(g j * g i))
    (i : Fin n) (I : Finset (Fin n)) :
    g i * ((I.sort (· ≤ ·)).map g).prod =
      if i ∈ I then
        (-signLt i I) • (((I.erase i).sort (· ≤ ·)).map g).prod
      else
        signLt i I • (((insert i I).sort (· ≤ ·)).map g).prod := by
  have h := spin_gen_mul_list_prod g hsq hanti i (I.sort (· ≤ ·)) (sort_pairwise_lt_spin I)
  have hlen : ((I.sort (· ≤ ·)).filter (fun j ↦ decide (j < i))).length =
      (I.filter (· < i)).card := by
    have hnd : ((I.sort (· ≤ ·)).filter (fun j ↦ decide (j < i))).Nodup :=
      (I.sort_nodup (· ≤ ·)).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp
  rw [hlen, sort_toFinset] at h
  simpa only [mem_sort, signLt_def, neg_one_mul] using h

section SpinMaskCalc

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

theorem spinCliffordMask_finset_eq_sort_prod (P : SpinHermitianPair hD) (x₀ : M) :
    ∀ {m : ℕ} (e : Fin m → TangentSpace I x₀) (J : Finset (Fin m)),
      spinCliffordMask P x₀ e (spinMaskOfFinset J) =
        ((J.sort (· ≤ ·)).map fun i ↦ spinClifford P x₀ (e i)).prod := by
  intro m
  induction m with
  | zero =>
    intro e J
    have hJ : J = ∅ := Subsingleton.elim J ∅
    subst hJ
    simp [spinCliffordMask_def, chiralCliffordMask_zero]
    rfl
  | succ m ih =>
    intro e J
    let J' : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.succ ∈ J
    have hmask : (fun j : Fin m ↦ spinMaskOfFinset J j.succ) = spinMaskOfFinset J' := by
      ext j; simp [spinMaskOfFinset, J']
    have hcons : spinCliffordMask P x₀ e (spinMaskOfFinset J) =
        (if decide ((0 : Fin (m + 1)) ∈ J) then spinClifford P x₀ (e 0)
          else 1) *
          spinCliffordMask P x₀ (fun j : Fin m ↦ e j.succ) (spinMaskOfFinset J') := by
      rw [← hmask]
      exact chiralCliffordMask_cons hD x₀ e (spinMaskOfFinset J)
    rw [hcons, ih (fun j ↦ e j.succ) J']
    by_cases h0 : (0 : Fin (m + 1)) ∈ J
    · have hsort : J.sort (· ≤ ·) = 0 :: (J'.sort (· ≤ ·)).map Fin.succ := by
        refine sort_eq_of_perm_pairwise ?_ ?_
        · refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr ?_
          · refine List.nodup_cons.mpr ⟨?_,
            (J'.sort_nodup (· ≤ ·)).map (Fin.succ_injective m)⟩
            simp only [List.mem_map, not_exists, not_and]
            intro a _ h; exact Fin.succ_ne_zero a h
          · intro a
            cases a using Fin.cases with
            | zero => simp [mem_toList, h0]
            | succ j => simp [mem_toList, J', Fin.succ_inj]
        · refine List.pairwise_cons.mpr ⟨fun a _ ↦ Fin.zero_le a, ?_⟩
          exact (J'.pairwise_sort (· ≤ ·)).map Fin.succ
            fun _ _ h ↦ Fin.succ_le_succ_iff.mpr h
      simp only [h0, decide_true, ↓reduceIte, hsort, List.map_cons, List.prod_cons,
        List.map_map, Function.comp_def]
    · have hsort : J.sort (· ≤ ·) = (J'.sort (· ≤ ·)).map Fin.succ := by
        refine sort_eq_of_perm_pairwise ?_ ?_
        · refine (List.perm_ext_iff_of_nodup
            ((J'.sort_nodup (· ≤ ·)).map (Fin.succ_injective m))
            (Finset.nodup_toList _)).mpr ?_
          intro a
          cases a using Fin.cases with
          | zero => simp [mem_toList, h0]
          | succ j => simp [mem_toList, J', Fin.succ_inj]
        · exact (J'.pairwise_sort (· ≤ ·)).map Fin.succ
            fun _ _ h ↦ Fin.succ_le_succ_iff.mpr h
      simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul, hsort,
        List.map_map, Function.comp_def]

theorem spinCliffordMask_finset_empty (P : SpinHermitianPair hD) (x₀ : M)
    {m : ℕ} (e : Fin m → TangentSpace I x₀) :
    spinCliffordMask P x₀ e (spinMaskOfFinset (∅ : Finset (Fin m))) = 1 := by
  rw [spinCliffordMask_finset_eq_sort_prod]
  simp

theorem spinCliffordMask_finset_singleton (P : SpinHermitianPair hD) (x₀ : M)
    {m : ℕ} (e : Fin m → TangentSpace I x₀) (i : Fin m) :
    spinCliffordMask P x₀ e (spinMaskOfFinset ({i} : Finset (Fin m))) =
      spinClifford P x₀ (e i) := by
  rw [spinCliffordMask_finset_eq_sort_prod]
  simp

theorem spinCliffordMask_finset_pair (P : SpinHermitianPair hD) (x₀ : M)
    {m : ℕ} (e : Fin m → TangentSpace I x₀) {p q : Fin m} (hpq : p < q) :
    spinCliffordMask P x₀ e (spinMaskOfFinset ({p, q} : Finset (Fin m))) =
      spinClifford P x₀ (e p) * spinClifford P x₀ (e q) := by
  have hsort : ({p, q} : Finset (Fin m)).sort (· ≤ ·) = [p, q] := by
    refine sort_eq_of_perm_pairwise ?_ ?_
    · refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr ?_
      · simp [hpq.ne]
      · intro a; simp [mem_toList]
    · simp [hpq.le]
  rw [spinCliffordMask_finset_eq_sort_prod, hsort]
  simp

theorem spinClifford_mul_spinCliffordMask_finset (P : SpinHermitianPair hD) (x₀ : M)
    {m : ℕ} {e : Fin m → TangentSpace I x₀} (he : Orthonormal ℝ e)
    (i : Fin m) (J : Finset (Fin m)) :
    spinClifford P x₀ (e i) * spinCliffordMask P x₀ e (spinMaskOfFinset J) =
      if i ∈ J then
        (-signLt i J) • spinCliffordMask P x₀ e (spinMaskOfFinset (J.erase i))
      else
        signLt i J • spinCliffordMask P x₀ e (spinMaskOfFinset (insert i J)) := by
  have hsq : ∀ a, spinClifford P x₀ (e a) * spinClifford P x₀ (e a) =
      (-1 : ℝ) • (1 : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) := fun a ↦ by
    change (chiralClifford hD x₀ (e a)).comp (chiralClifford hD x₀ (e a)) = _
    rw [chiralClifford_comp_self_of_norm_one hD x₀ (he.1 a), neg_one_smul]
    rfl
  have hanti : ∀ {a b}, a ≠ b →
      spinClifford P x₀ (e a) * spinClifford P x₀ (e b) =
        -(spinClifford P x₀ (e b) * spinClifford P x₀ (e a)) := fun {a b} hab ↦
    chiralClifford_anticomm_of_ortho hD x₀ (he.2 hab)
  have h := spin_gen_mul_sorted_prod (fun a ↦ spinClifford P x₀ (e a)) hsq hanti i J
  simpa only [spinCliffordMask_finset_eq_sort_prod] using h

theorem spinCliffCoeff_spinCliffordMask_finset (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (I J : Finset (Fin (4 * (k + 1)))) :
    spinCliffCoeff P x₀ b (spinMaskOfFinset I)
        (spinCliffordMask P x₀ b (spinMaskOfFinset J)) =
      if I = J then 1 else 0 := by
  rw [spinCliffCoeff_eq_trace]
  by_cases hIJ : I = J
  · subst hIJ
    simp only [↓reduceIte]
    change (2 : ℂ) ^ (-(2 * (k + 1) : ℤ)) * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x₀)
        ((chiralCliffordMaskInv hD x₀ b.orthonormal (spinMaskOfFinset I) *
          chiralCliffordMask hD x₀ b (spinMaskOfFinset I)).toLinearMap) = 1
    rw [chiralCliffordMaskInv_mul_self]
    let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x₀) :=
      VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x₀
    change (2 : ℂ) ^ (-(2 * (k + 1) : ℤ)) * LinearMap.trace ℂ _ LinearMap.id = 1
    rw [LinearMap.trace_id, finrank_spinTotal_fiber hD x₀,
      show -(2 * (k + 1) : ℤ) = -((2 * (k + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
  · have hne : spinMaskOfFinset J ≠ spinMaskOfFinset I :=
      fun h ↦ hIJ (spinMaskOfFinset_injective.mp h.symm)
    simp only [hIJ, ↓reduceIte]
    change (2 : ℂ) ^ (-(2 * (k + 1) : ℤ)) * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x₀)
        ((chiralCliffordMaskInv hD x₀ b.orthonormal (spinMaskOfFinset I) *
          chiralCliffordMask hD x₀ b (spinMaskOfFinset J)).toLinearMap) = 0
    rw [trace_chiralCliffordMaskInv_mul_of_ne hD x₀ b.orthonormal hne, mul_zero]

@[simp]
theorem spinCliffCoeff_one (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (I : Finset (Fin (4 * (k + 1)))) :
    spinCliffCoeff P x₀ b (spinMaskOfFinset I) 1 = if I = ∅ then 1 else 0 := by
  rw [← spinCliffordMask_finset_empty P x₀ b, spinCliffCoeff_spinCliffordMask_finset]

theorem spinCliffCoeff_sum_repr (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (T : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :
    (∑ J : Finset (Fin (4 * (k + 1))),
      spinCliffCoeff P x₀ b (spinMaskOfFinset J) T •
        spinCliffordMask P x₀ b (spinMaskOfFinset J)) = T := by
  have hsum := chiralCliffordMaskBasis_sum_repr hD x₀ b.orthonormal T
  refine (Fintype.sum_equiv (spinMaskEquiv (4 * (k + 1))) _ _ fun J ↦ ?_).trans hsum
  rfl

theorem spinCliffCoeff_smul_real (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (f : Fin (4 * (k + 1)) → Bool) (c : ℝ) (T : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :
    spinCliffCoeff P x₀ b f (c • T) = c • spinCliffCoeff P x₀ b f T := by
  rw [← spinCliffCoeffCLM_apply, ContinuousLinearMap.restrictScalars_smul, map_smul,
    spinCliffCoeffCLM_apply]

theorem spinCliffCoeff_smul_complex (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (f : Fin (4 * (k + 1)) → Bool) (c : ℂ) (T : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :
    spinCliffCoeff P x₀ b f (c • T) = c * spinCliffCoeff P x₀ b f T := by
  rw [spinCliffCoeff_eq_trace, spinCliffCoeff_eq_trace]
  let ψ : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀ :=
    chiralCliffordMaskInv hD x₀ b.orthonormal f
  change (2 : ℂ) ^ (-(2 * (k + 1) : ℤ)) *
      LinearMap.trace ℂ (SpinSpace P x₀) (ψ.comp (c • T)).toLinearMap =
    c * ((2 : ℂ) ^ (-(2 * (k + 1) : ℤ)) *
      LinearMap.trace ℂ (SpinSpace P x₀) (ψ.comp T).toLinearMap)
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_smul,
    map_smul, smul_eq_mul]
  ring

theorem spinCliffCoeff_zero (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (f : Fin (4 * (k + 1)) → Bool) :
    spinCliffCoeff P x₀ b f 0 = 0 := by
  rw [← spinCliffCoeffCLM_apply]
  change spinCliffCoeffCLM P x₀ b f 0 = 0
  exact map_zero _

theorem spinCliffCoeff_sum {ι : Type*} (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (f : Fin (4 * (k + 1)) → Bool) (s : Finset ι)
    (g : ι → SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :
    spinCliffCoeff P x₀ b f (∑ a ∈ s, g a) =
      ∑ a ∈ s, spinCliffCoeff P x₀ b f (g a) := by
  rw [← spinCliffCoeffCLM_apply]
  have hsum : ContinuousLinearMap.restrictScalars ℝ (∑ a ∈ s, g a) =
      ∑ a ∈ s, (g a).restrictScalars ℝ := by
    ext v; simp
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ spinCliffCoeffCLM_apply P x₀ b f (g a)

theorem spinCliffCoeff_spinClifford_mul (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (I : Finset (Fin (4 * (k + 1)))) (i : Fin (4 * (k + 1)))
    (T : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :
    spinCliffCoeff P x₀ b (spinMaskOfFinset I) (spinClifford P x₀ (b i) * T) =
      if i ∈ I then
        ((signLt i I : ℝ) : ℂ) * spinCliffCoeff P x₀ b (spinMaskOfFinset (I.erase i)) T
      else
        ((-signLt i I : ℝ) : ℂ) *
          spinCliffCoeff P x₀ b (spinMaskOfFinset (insert i I)) T := by
  have hbasis : ∀ J : Finset (Fin (4 * (k + 1))),
      spinCliffCoeff P x₀ b (spinMaskOfFinset I)
          (spinClifford P x₀ (b i) * spinCliffordMask P x₀ b (spinMaskOfFinset J)) =
        if i ∈ I then
          ((signLt i I : ℝ) : ℂ) *
            spinCliffCoeff P x₀ b (spinMaskOfFinset (I.erase i))
              (spinCliffordMask P x₀ b (spinMaskOfFinset J))
        else
          ((-signLt i I : ℝ) : ℂ) *
            spinCliffCoeff P x₀ b (spinMaskOfFinset (insert i I))
              (spinCliffordMask P x₀ b (spinMaskOfFinset J)) := by
    intro J
    rw [spinClifford_mul_spinCliffordMask_finset P x₀ b.orthonormal i J]
    split_ifs with hiJ hiI₁ hiI₂
    · rw [spinCliffCoeff_smul_real, spinCliffCoeff_spinCliffordMask_finset,
        spinCliffCoeff_spinCliffordMask_finset]
      have hne1 : I ≠ J.erase i := fun h ↦ Finset.notMem_erase i J (h ▸ hiI₁)
      have hne2 : I.erase i ≠ J := fun h ↦ Finset.notMem_erase i I (h ▸ hiJ)
      simp [hne1, hne2]
    · rw [spinCliffCoeff_smul_real, spinCliffCoeff_spinCliffordMask_finset,
        spinCliffCoeff_spinCliffordMask_finset]
      have hiff : I = J.erase i ↔ insert i I = J :=
        ⟨fun h ↦ by rw [h, insert_erase hiJ], fun h ↦ by rw [← h, erase_insert hiI₁]⟩
      by_cases hEq : I = J.erase i
      · simp only [hEq, insert_erase hiJ, ↓reduceIte, mul_one,
          Complex.real_smul, Complex.ofReal_neg, signLt_erase_spin]
      · simp only [hEq, mt hiff.mpr hEq, ↓reduceIte, smul_zero, mul_zero]
    · rw [spinCliffCoeff_smul_real, spinCliffCoeff_spinCliffordMask_finset,
        spinCliffCoeff_spinCliffordMask_finset]
      have hiff : I = insert i J ↔ I.erase i = J :=
        ⟨fun h ↦ by rw [h, erase_insert hiJ], fun h ↦ by rw [← h, insert_erase hiI₂]⟩
      by_cases hEq : I = insert i J
      · simp only [hEq, erase_insert hiJ, ↓reduceIte, mul_one,
          Complex.real_smul, signLt_insert_spin]
      · simp only [hEq, mt hiff.mpr hEq, ↓reduceIte, smul_zero, mul_zero]
    · rw [spinCliffCoeff_smul_real, spinCliffCoeff_spinCliffordMask_finset,
        spinCliffCoeff_spinCliffordMask_finset]
      have hne1 : I ≠ insert i J := fun h ↦ hiI₂ (h ▸ mem_insert_self i J)
      have hne2 : insert i I ≠ J := fun h ↦ hiJ (h ▸ mem_insert_self i I)
      simp [hne1, hne2]
  have hsum_coeff : ∀ (f : Finset (Fin (4 * (k + 1))))
      (g : Finset (Fin (4 * (k + 1))) → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)),
      spinCliffCoeff P x₀ b (spinMaskOfFinset f) (∑ J, g J) =
        ∑ J, spinCliffCoeff P x₀ b (spinMaskOfFinset f) (g J) := fun f g ↦
    spinCliffCoeff_sum P x₀ b (spinMaskOfFinset f) Finset.univ g
  conv_lhs => rw [← spinCliffCoeff_sum_repr P x₀ b T, Finset.mul_sum]
  rw [hsum_coeff]
  split_ifs with hiI
  · conv_rhs => rw [← spinCliffCoeff_sum_repr P x₀ b T]
    rw [hsum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [mul_smul_comm, spinCliffCoeff_smul_complex, spinCliffCoeff_smul_complex]
    have hb := hbasis J
    simp only [hiI, ↓reduceIte] at hb
    rw [hb]; ring
  · conv_rhs => rw [← spinCliffCoeff_sum_repr P x₀ b T]
    rw [hsum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [mul_smul_comm, spinCliffCoeff_smul_complex, spinCliffCoeff_smul_complex]
    have hb := hbasis J
    simp only [hiI, ↓reduceIte] at hb
    rw [hb]; ring

end SpinMaskCalc

end FinsetCliffordMask

/-! ### 2. Complex scalar polynomial symbol `spinPolySymbol` -/

section SpinPolySymbol

/-- Complex scalar polynomial symbol readout extracting the `e^I`-coefficient of `evalVec x P`. -/
def spinPolySymbol {n : ℕ} (P : MvPolynomial (Fin n) (EvenExterior n))
    (I : Finset (Fin n)) (x : Fin n → ℝ) : ℂ :=
  ((extCoord n I
    ((evalVec x P : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) : ℝ) : ℂ)

theorem spinPolySymbol_def {n : ℕ} (P : MvPolynomial (Fin n) (EvenExterior n))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinPolySymbol P I x =
      ((extCoord n I
        ((evalVec x P : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) : ℝ) : ℂ) :=
  rfl

@[simp]
theorem spinPolySymbol_one {n : ℕ} (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinPolySymbol (1 : MvPolynomial (Fin n) (EvenExterior n)) I x =
      if I = ∅ then 1 else 0 := by
  rw [spinPolySymbol_def, map_one, OneMemClass.coe_one, extCoord_one]
  split_ifs <;> simp

theorem spinPolySymbol_add {n : ℕ} (P Q : MvPolynomial (Fin n) (EvenExterior n))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinPolySymbol (P + Q) I x = spinPolySymbol P I x + spinPolySymbol Q I x := by
  simp [spinPolySymbol_def]

theorem spinPolySymbol_neg {n : ℕ} (P : MvPolynomial (Fin n) (EvenExterior n))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinPolySymbol (-P) I x = -spinPolySymbol P I x := by
  simp [spinPolySymbol_def]

theorem spinPolySymbol_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin n) (EvenExterior n))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinPolySymbol (∑ a ∈ s, P a) I x = ∑ a ∈ s, spinPolySymbol (P a) I x := by
  induction s using Finset.cons_induction with
  | empty => simp [spinPolySymbol_def]
  | cons a s ha ih => rw [sum_cons, sum_cons, spinPolySymbol_add, ih]

private lemma spin_evalVec_real_smul {n : ℕ} (x : Fin n → ℝ) (c : ℝ)
    (f : MvPolynomial (Fin n) (EvenExterior n)) :
    evalVec x (c • f) = c • evalVec x f := by
  rw [Algebra.smul_def, Algebra.smul_def,
    show algebraMap ℝ (MvPolynomial (Fin n) (EvenExterior n)) c =
      MvPolynomial.C (algebraMap ℝ (EvenExterior n) c) from rfl,
    map_mul, evalVec_C]

private lemma spin_C_real_smul {n : ℕ} (c : ℝ) (r : EvenExterior n) :
    (MvPolynomial.C (c • r) : MvPolynomial (Fin n) (EvenExterior n)) =
      c • MvPolynomial.C r := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  rfl

theorem spinPolySymbol_smul {n : ℕ} (c : ℝ) (P : MvPolynomial (Fin n) (EvenExterior n))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinPolySymbol (c • P) I x = c • spinPolySymbol P I x := by
  simp [spinPolySymbol_def, spin_evalVec_real_smul, Complex.real_smul]

theorem spinPolySymbol_X_mul {n : ℕ} (b : Fin n)
    (P : MvPolynomial (Fin n) (EvenExterior n))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinPolySymbol (MvPolynomial.X b * P) I x = (x b : ℂ) * spinPolySymbol P I x := by
  simp [spinPolySymbol_def, Algebra.algebraMap_eq_smul_one]

/-- Exterior wedge action of `extGen n i` on a `ℂ`-valued symbol family `S`. -/
def spinExtSymMul {n : ℕ} (i : Fin n)
    (S : Finset (Fin n) → (Fin n → ℝ) → ℂ)
    (I : Finset (Fin n)) (x : Fin n → ℝ) : ℂ :=
  if i ∈ I then ((signLt i I : ℝ) : ℂ) * S (I.erase i) x else 0

theorem spinExtSymMul_def {n : ℕ} (i : Fin n)
    (S : Finset (Fin n) → (Fin n → ℝ) → ℂ)
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinExtSymMul i S I x = if i ∈ I then ((signLt i I : ℝ) : ℂ) * S (I.erase i) x else 0 :=
  rfl

theorem spinPolySymbol_pderiv {n : ℕ} (P : MvPolynomial (Fin n) (EvenExterior n))
    (I : Finset (Fin n)) (a : Fin n) (x : Fin n → ℝ) :
    fderiv ℝ (spinPolySymbol P I) x (Pi.single a 1) =
      spinPolySymbol (MvPolynomial.pderiv a P) I x := by
  let L : EvenExterior n →ₗ[ℝ] ℂ :=
    { toFun := fun r ↦ ((extCoord n I (r : ExteriorAlgebra ℝ (Fin n → ℝ)) : ℝ) : ℂ)
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp [Complex.real_smul] }
  have hfun : spinPolySymbol P I = fun y ↦ L (evalVec y P) := rfl
  have hfderiv := hasFDerivAt_comp_evalVec L P x
  rw [← hfun] at hfderiv
  rw [hfderiv.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single a]
  · simp [Pi.single_eq_same, L, spinPolySymbol_def]
  · intro c _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem spinPolySymbol_C_extGen_mul_extGen_mul {n : ℕ} (p q : Fin n)
    (P : MvPolynomial (Fin n) (EvenExterior n))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinPolySymbol
        (MvPolynomial.C (⟨extGen n p * extGen n q, extGen_mul_mem_evenExterior n p q⟩ :
          EvenExterior n) * P) I x =
      spinExtSymMul p (spinExtSymMul q (spinPolySymbol P)) I x := by
  rw [spinExtSymMul_def, spinPolySymbol_def]
  by_cases hp : p ∈ I
  · simp only [hp, ↓reduceIte, spinExtSymMul_def]
    by_cases hq : q ∈ I.erase p
    · simp only [hq, ↓reduceIte, spinPolySymbol_def, map_mul, evalVec_C, Subalgebra.coe_mul,
        mul_assoc, extCoord_extGen_mul, hp, Complex.ofReal_mul]
    · simp [hq, hp, mul_assoc, extCoord_extGen_mul]
  · simp [hp, mul_assoc, extCoord_extGen_mul]

private lemma spinPolySymbol_C_twoForm_mul {n : ℕ} (η : EvenExterior n)
    (c : Fin n → Fin n → ℝ)
    (hη : (η : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, c i j • (extGen n i * extGen n j))
    (P : MvPolynomial (Fin n) (EvenExterior n))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinPolySymbol (MvPolynomial.C η * P) I x =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
        c i j • spinExtSymMul i (spinExtSymMul j (spinPolySymbol P)) I x := by
  have hη_eq : η = (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
      c i j • (⟨extGen n i * extGen n j, extGen_mul_mem_evenExterior n i j⟩ :
        EvenExterior n) := Subtype.ext (by
    rw [hη, SetLike.val_smul, evenExterior_coe_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evenExterior_coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ rfl)
  have h1 : MvPolynomial.C η * P =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, c i j •
        (MvPolynomial.C (⟨extGen n i * extGen n j,
          extGen_mul_mem_evenExterior n i j⟩ : EvenExterior n) * P) := by
    simp only [hη_eq, spin_C_real_smul, map_sum, Finset.sum_mul, smul_mul_assoc]
  rw [h1, spinPolySymbol_smul, spinPolySymbol_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spinPolySymbol_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [spinPolySymbol_smul, spinPolySymbol_C_extGen_mul_extGen_mul]

theorem spinPolySymbol_covDerivOp {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (Ω : Matrix (Fin n) (Fin n) (EvenExterior n))
    (hΩ : ∀ a b : Fin n, (Ω a b : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      (1 / 2 : ℝ) • ∑ p : Fin n, ∑ q : Fin n, R p q a b • (extGen n p * extGen n q))
    (P : MvPolynomial (Fin n) (EvenExterior n))
    (a : Fin n) (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinPolySymbol (covDerivOp Ω a P) I x =
      fderiv ℝ (spinPolySymbol P I) x (Pi.single a 1) +
        (1 / 4 : ℝ) • ∑ b : Fin n, x b •
          ((1 / 2 : ℝ) • ∑ p : Fin n, ∑ q : Fin n,
            R p q a b • spinExtSymMul p (spinExtSymMul q (spinPolySymbol P)) I x) := by
  have hcov : covDerivOp Ω a P = MvPolynomial.pderiv a P +
      (1 / 4 : ℝ) • ∑ b : Fin n,
        MvPolynomial.X b * (MvPolynomial.C (Ω a b) * P) := by
    have hcov_def : covDerivOp Ω a P = MvPolynomial.pderiv a P +
        ((1 / 4 : ℝ) • ∑ b : Fin n, MvPolynomial.C (Ω a b) * MvPolynomial.X b) * P := rfl
    simp only [hcov_def, Finset.sum_mul, smul_mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hcov, spinPolySymbol_add, spinPolySymbol_pderiv, spinPolySymbol_smul, spinPolySymbol_sum]
  congr 2
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [spinPolySymbol_X_mul,
    spinPolySymbol_C_twoForm_mul (Ω a b) (fun p q ↦ R p q a b) (hΩ a b)]
  simp [Complex.real_smul]

end SpinPolySymbol

section HadamardComplex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem exists_hadamard_getzlerDom_complex {n : ℕ} {p : M}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) {r₁ : ℝ} (hr₁ : 0 < r₁)
    {a : TangentSpace I p → ℂ} (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 r₁))
    (ha0 : a 0 = 0) :
    ∃ h : ℝ × (Fin n → ℝ) → ℂ,
      ContDiffOn ℝ ∞ h (getzlerDom b r₁) ∧
      (∀ u x, (u, x) ∈ getzlerDom b r₁ →
        a (coordVec b (u • x)) = (u : ℂ) * h (u, x)) ∧
      (∀ x, h (0, x) = fderiv ℝ a 0 (coordVec b x)) := by
  let aRe : TangentSpace I p → ℝ := fun v ↦ (a v).re
  let aIm : TangentSpace I p → ℝ := fun v ↦ (a v).im
  have haRe : ContDiffOn ℝ ∞ aRe (Metric.ball 0 r₁) :=
    Complex.reCLM.contDiff.comp_contDiffOn ha
  have haIm : ContDiffOn ℝ ∞ aIm (Metric.ball 0 r₁) :=
    Complex.imCLM.contDiff.comp_contDiffOn ha
  have haRe0 : aRe 0 = 0 := by simp [aRe, ha0]
  have haIm0 : aIm 0 = 0 := by simp [aIm, ha0]
  obtain ⟨hRe, hhRe_cd, hhRe_eq, hhRe_0⟩ := exists_hadamard_getzlerDom b haRe haRe0
  obtain ⟨hIm, hhIm_cd, hhIm_eq, hhIm_0⟩ := exists_hadamard_getzlerDom b haIm haIm0
  let h : ℝ × (Fin n → ℝ) → ℂ := fun q ↦ (hRe q : ℂ) + Complex.I * (hIm q : ℂ)
  have hh_cd : ContDiffOn ℝ ∞ h (getzlerDom b r₁) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hhRe_cd).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hhIm_cd))
  refine ⟨h, hh_cd, fun u x hq ↦ ?_, fun x ↦ ?_⟩
  · apply Complex.ext
    · simp only [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.add_re, Complex.I_re, Complex.I_im, zero_mul]
      simpa [aRe] using hhRe_eq u x hq
    · simp only [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.add_im, Complex.I_re, Complex.I_im, one_mul]
      simpa [aIm] using hhIm_eq u x hq
  · have hda : DifferentiableAt ℝ a 0 :=
      ((ha.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hr₁))).differentiableAt (by simp)).hasFDerivAt.differentiableAt
    have hre_f : fderiv ℝ aRe 0 (coordVec b x) = (fderiv ℝ a 0 (coordVec b x)).re := by
      have hc := (Complex.reCLM.hasFDerivAt.comp (0 : TangentSpace I p) hda.hasFDerivAt).fderiv
      exact congrArg (fun φ : TangentSpace I p →L[ℝ] ℝ ↦ φ (coordVec b x)) hc
    have him_f : fderiv ℝ aIm 0 (coordVec b x) = (fderiv ℝ a 0 (coordVec b x)).im := by
      have hc := (Complex.imCLM.hasFDerivAt.comp (0 : TangentSpace I p) hda.hasFDerivAt).fderiv
      exact congrArg (fun φ : TangentSpace I p →L[ℝ] ℝ ↦ φ (coordVec b x)) hc
    dsimp only [h]
    rw [hhRe_0, hhIm_0, hre_f, him_f, mul_comm Complex.I, Complex.re_add_im]

end HadamardComplex

/-! ### 3. Smooth Getzler rescaling calculus on `SpinSpace P x₀ →L[ℂ] SpinSpace P x₀` -/

section HasSpinGetzlerCalculus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- **Smooth Spin Getzler rescaling predicate**: `f` has Getzler symbol `S` at weight `w` on
`B(0, r₁)` if for every subset `I` there is a smooth `g_I : getzlerDom b r₁ → ℂ` satisfying
`u^w • spinCliffCoeff ... (spinMaskOfFinset I) (f (coordVec b (u • x))) = u^|I| • g_I (u, x)`
and `g_I (0, x) = S I x`. -/
def HasSpinGetzlerSymbol (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (r₁ : ℝ) (w : ℕ)
    (f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀))
    (S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ) : Prop :=
  ∀ I : Finset (Fin (4 * (k + 1))),
    ∃ g : ℝ × (Fin (4 * (k + 1)) → ℝ) → ℂ,
      ContDiffOn ℝ ∞ g (getzlerDom b r₁) ∧
      (∀ u x, (u, x) ∈ getzlerDom b r₁ →
        (u ^ w) • spinCliffCoeff P x₀ b (spinMaskOfFinset I) (f (coordVec b (u • x))) =
          (u ^ I.card) • g (u, x)) ∧
      (∀ x, g (0, x) = S I x)

theorem hasSpinGetzlerSymbol_iff (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (r₁ : ℝ) (w : ℕ)
    (f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀))
    (S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ) :
    HasSpinGetzlerSymbol P x₀ b r₁ w f S ↔
      ∀ I : Finset (Fin (4 * (k + 1))),
        ∃ g : ℝ × (Fin (4 * (k + 1)) → ℝ) → ℂ,
          ContDiffOn ℝ ∞ g (getzlerDom b r₁) ∧
          (∀ u x, (u, x) ∈ getzlerDom b r₁ →
            (u ^ w) • spinCliffCoeff P x₀ b (spinMaskOfFinset I) (f (coordVec b (u • x))) =
              (u ^ I.card) • g (u, x)) ∧
          (∀ x, g (0, x) = S I x) := by rfl

theorem hasSpinGetzlerSymbol_zero (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (r₁ : ℝ) (w : ℕ) :
    HasSpinGetzlerSymbol P x₀ b r₁ w (fun _ ↦ 0) (fun _ _ ↦ 0) :=
  fun _ ↦ ⟨fun _ ↦ 0, contDiffOn_const,
    fun _ _ _ ↦ by simp [spinCliffCoeff_zero], fun _ ↦ rfl⟩

theorem hasSpinGetzlerSymbol_one (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (r₁ : ℝ) :
    HasSpinGetzlerSymbol P x₀ b r₁ 0 (fun _ ↦ 1) (fun I _ ↦ if I = ∅ then 1 else 0) := by
  intro I
  refine ⟨fun _ ↦ if I = ∅ then 1 else 0, contDiffOn_const, fun u x _ ↦ ?_, fun _ ↦ rfl⟩
  rw [pow_zero, one_smul, spinCliffCoeff_one]
  split_ifs with hI
  · subst hI; simp
  · simp

theorem hasSpinGetzlerSymbol_add {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)} {r₁ : ℝ} {w : ℕ}
    {f₁ f₂ : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S₁ S₂ : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (h₁ : HasSpinGetzlerSymbol P x₀ b r₁ w f₁ S₁)
    (h₂ : HasSpinGetzlerSymbol P x₀ b r₁ w f₂ S₂) :
    HasSpinGetzlerSymbol P x₀ b r₁ w (fun v ↦ f₁ v + f₂ v)
      (fun I x ↦ S₁ I x + S₂ I x) := by
  intro I
  obtain ⟨g₁, hg₁, heq₁, h0₁⟩ := h₁ I
  obtain ⟨g₂, hg₂, heq₂, h0₂⟩ := h₂ I
  refine ⟨fun q ↦ g₁ q + g₂ q, hg₁.add hg₂, fun u x hq ↦ ?_,
    fun x ↦ by dsimp only; rw [h0₁, h0₂]⟩
  dsimp only
  rw [← spinCliffCoeffCLM_apply, ContinuousLinearMap.restrictScalars_add, map_add, smul_add,
    smul_add, spinCliffCoeffCLM_apply, spinCliffCoeffCLM_apply, heq₁ u x hq, heq₂ u x hq]

theorem hasSpinGetzlerSymbol_neg {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)} {r₁ : ℝ} {w : ℕ}
    {f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : HasSpinGetzlerSymbol P x₀ b r₁ w f S) :
    HasSpinGetzlerSymbol P x₀ b r₁ w (fun v ↦ -f v) (fun I x ↦ -S I x) := by
  intro I
  obtain ⟨g, hg, heq, h0⟩ := hf I
  refine ⟨fun q ↦ -g q, hg.neg, fun u x hq ↦ ?_, fun x ↦ by dsimp only; rw [h0]⟩
  dsimp only
  rw [← spinCliffCoeffCLM_apply, ContinuousLinearMap.restrictScalars_neg, map_neg,
    spinCliffCoeffCLM_apply, smul_neg, smul_neg, heq u x hq]

theorem hasSpinGetzlerSymbol_sub {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)} {r₁ : ℝ} {w : ℕ}
    {f₁ f₂ : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S₁ S₂ : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (h₁ : HasSpinGetzlerSymbol P x₀ b r₁ w f₁ S₁)
    (h₂ : HasSpinGetzlerSymbol P x₀ b r₁ w f₂ S₂) :
    HasSpinGetzlerSymbol P x₀ b r₁ w (fun v ↦ f₁ v - f₂ v)
      (fun I x ↦ S₁ I x - S₂ I x) := by
  simpa only [sub_eq_add_neg] using hasSpinGetzlerSymbol_add h₁ (hasSpinGetzlerSymbol_neg h₂)

theorem hasSpinGetzlerSymbol_const_smul {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)} {r₁ : ℝ} {w : ℕ}
    (c : ℝ) {f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : HasSpinGetzlerSymbol P x₀ b r₁ w f S) :
    HasSpinGetzlerSymbol P x₀ b r₁ w (fun v ↦ c • f v) (fun I x ↦ c • S I x) := by
  intro I
  obtain ⟨g, hg, heq, h0⟩ := hf I
  refine ⟨fun q ↦ c • g q, (contDiffOn_const (c := c)).smul hg, fun u x hq ↦ ?_,
    fun x ↦ by dsimp only; rw [h0]⟩
  dsimp only
  rw [← spinCliffCoeffCLM_apply, ContinuousLinearMap.restrictScalars_smul, map_smul,
    spinCliffCoeffCLM_apply, smul_comm, heq u x hq, smul_comm]

theorem hasSpinGetzlerSymbol_sum {P : SpinHermitianPair hD} {x₀ : M} {ι : Type*} (s : Finset ι)
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)} {r₁ : ℝ} {w : ℕ}
    {f : ι → TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S : ι → Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : ∀ a ∈ s, HasSpinGetzlerSymbol P x₀ b r₁ w (f a) (S a)) :
    HasSpinGetzlerSymbol P x₀ b r₁ w (fun v ↦ ∑ a ∈ s, f a v)
      (fun I x ↦ ∑ a ∈ s, S a I x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasSpinGetzlerSymbol_zero P x₀ b r₁ w
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact hasSpinGetzlerSymbol_add (hf a (mem_cons_self a s))
      (ih fun c hc ↦ hf c (mem_cons_of_mem hc))

theorem hasSpinGetzlerSymbol_congr_symbol {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)} {r₁ : ℝ} {w : ℕ}
    {f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S₁ S₂ : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : HasSpinGetzlerSymbol P x₀ b r₁ w f S₁) (hS : ∀ I x, S₁ I x = S₂ I x) :
    HasSpinGetzlerSymbol P x₀ b r₁ w f S₂ := by
  intro I
  obtain ⟨g, hg, heq, h0⟩ := hf I
  exact ⟨g, hg, heq, fun x ↦ (h0 x).trans (hS I x)⟩

theorem hasSpinGetzlerSymbol_congr_fun {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)} {r₁ : ℝ} {w : ℕ}
    {f₁ f₂ : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : HasSpinGetzlerSymbol P x₀ b r₁ w f₁ S)
    (hfeq : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r₁, f₁ v = f₂ v) :
    HasSpinGetzlerSymbol P x₀ b r₁ w f₂ S := by
  intro I
  obtain ⟨g, hg, heq, h0⟩ := hf I
  refine ⟨g, hg, fun u x hq ↦ ?_, h0⟩
  have hq' := hq
  rw [getzlerDom_def, Set.mem_ofPred_eq] at hq'
  rw [← hfeq _ hq']
  exact heq u x hq

theorem hasSpinGetzlerSymbol_bump {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)} {r₁ : ℝ} {w d : ℕ}
    (hd : 1 ≤ d)
    {f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : HasSpinGetzlerSymbol P x₀ b r₁ w f S) :
    HasSpinGetzlerSymbol P x₀ b r₁ (w + d) f (fun _ _ ↦ 0) := by
  intro I
  obtain ⟨g, hg, heq, _⟩ := hf I
  refine ⟨fun q ↦ (q.1 ^ d) • g q, (contDiffOn_fst.pow d).smul hg,
    fun u x hq ↦ ?_, fun x ↦ ?_⟩
  · rw [pow_add, mul_comm (u ^ w), mul_smul, heq u x hq, smul_comm]
  · simp [zero_pow (by omega : d ≠ 0)]

theorem hasSpinGetzlerSymbol_mul_scalar {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)} {r₁ : ℝ} {w : ℕ}
    {a : TangentSpace I x₀ → ℝ} (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 r₁))
    {f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : HasSpinGetzlerSymbol P x₀ b r₁ w f S) :
    HasSpinGetzlerSymbol P x₀ b r₁ w (fun v ↦ a v • f v) (fun I x ↦ a 0 • S I x) := by
  intro I
  obtain ⟨g, hg, heq, h0⟩ := hf I
  have ha_comp : ContDiffOn ℝ ∞
      (fun q : ℝ × (Fin (4 * (k + 1)) → ℝ) ↦ a (coordVec b (q.1 • q.2)))
      (getzlerDom b r₁) :=
    ha.comp ((contDiff_coordVec b).comp (contDiff_fst.smul contDiff_snd)).contDiffOn
      fun _ hq ↦ by rwa [getzlerDom_def, Set.mem_ofPred_eq] at hq
  refine ⟨fun q ↦ a (coordVec b (q.1 • q.2)) • g q, ha_comp.smul hg,
    fun u x hq ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [← spinCliffCoeffCLM_apply, ContinuousLinearMap.restrictScalars_smul, map_smul,
      spinCliffCoeffCLM_apply, smul_comm, heq u x hq, smul_comm]
  · simp [h0]

theorem hasSpinGetzlerSymbol_clifford_mul {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)} {r₁ : ℝ} {w : ℕ}
    (i : Fin (4 * (k + 1)))
    {f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : HasSpinGetzlerSymbol P x₀ b r₁ w f S) :
    HasSpinGetzlerSymbol P x₀ b r₁ (w + 1)
      (fun v ↦ spinClifford P x₀ (b i) * f v) (spinExtSymMul i S) := by
  intro I
  by_cases hi : i ∈ I
  · obtain ⟨g, hg, heq, h0⟩ := hf (I.erase i)
    refine ⟨fun q ↦ ((signLt i I : ℝ) : ℂ) * g q,
      (contDiffOn_const (c := ((signLt i I : ℝ) : ℂ))).mul hg,
      fun u x hq ↦ ?_, fun x ↦ ?_⟩
    · have hcard : (I.erase i).card + 1 = I.card := by
        rw [card_erase_of_mem hi]; exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)
      dsimp only
      rw [spinCliffCoeff_spinClifford_mul]
      simp only [hi, ↓reduceIte]
      have hsub := congrArg (fun z : ℂ ↦ ((signLt i I : ℝ) : ℂ) * z) (heq u x hq)
      simp only [Complex.real_smul, Complex.ofReal_pow] at hsub ⊢
      rw [← hcard, pow_succ]
      calc
        (u : ℂ) ^ (w + 1) * (((signLt i I : ℝ) : ℂ) *
            spinCliffCoeff P x₀ b (spinMaskOfFinset (I.erase i))
              (f (coordVec b (u • x)))) =
          (u : ℂ) * (((signLt i I : ℝ) : ℂ) * ((u : ℂ) ^ w *
            spinCliffCoeff P x₀ b (spinMaskOfFinset (I.erase i))
              (f (coordVec b (u • x))))) := by rw [pow_succ]; ring
        _ = (u : ℂ) * (((signLt i I : ℝ) : ℂ) *
              ((u : ℂ) ^ (I.erase i).card * g (u, x))) := by rw [hsub]
        _ = ((u : ℂ) ^ (I.erase i).card * (u : ℂ)) *
              (((signLt i I : ℝ) : ℂ) * g (u, x)) := by ring
    · simp [spinExtSymMul_def, hi, h0]
  · obtain ⟨g, hg, heq, _⟩ := hf (insert i I)
    refine ⟨fun q ↦ ((-signLt i I : ℝ) : ℂ) * ((q.1 : ℂ) ^ 2) * g q,
      ((contDiffOn_const (c := ((-signLt i I : ℝ) : ℂ))).mul
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_fst).pow 2)).mul hg,
      fun u x hq ↦ ?_, fun x ↦ ?_⟩
    · have hcard : (insert i I).card = I.card + 1 := Finset.card_insert_of_notMem hi
      dsimp only
      rw [spinCliffCoeff_spinClifford_mul]
      simp only [hi, ↓reduceIte]
      have hsub := congrArg (fun z : ℂ ↦ ((-signLt i I : ℝ) : ℂ) * z) (heq u x hq)
      simp only [Complex.real_smul, Complex.ofReal_pow] at hsub ⊢
      calc
        (u : ℂ) ^ (w + 1) * (((-signLt i I : ℝ) : ℂ) *
            spinCliffCoeff P x₀ b (spinMaskOfFinset (insert i I))
              (f (coordVec b (u • x)))) =
          (u : ℂ) * (((-signLt i I : ℝ) : ℂ) * ((u : ℂ) ^ w *
            spinCliffCoeff P x₀ b (spinMaskOfFinset (insert i I))
              (f (coordVec b (u • x))))) := by rw [pow_succ]; ring
        _ = (u : ℂ) * (((-signLt i I : ℝ) : ℂ) *
              ((u : ℂ) ^ (insert i I).card * g (u, x))) := by rw [hsub]
        _ = (u : ℂ) ^ I.card * (((-signLt i I : ℝ) : ℂ) * (u : ℂ) ^ 2 * g (u, x)) := by
            rw [hcard, pow_succ]; ring
    · simp [spinExtSymMul_def, hi]

theorem hasSpinGetzlerSymbol_hadamard_clifford_mul_clifford
    {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)}
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    {w : ℕ} {a : TangentSpace I x₀ → ℂ} (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 r₁))
    (ha0 : a 0 = 0) (j₁ j₂ : Fin (4 * (k + 1)))
    {f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : HasSpinGetzlerSymbol P x₀ b r₁ w f S) :
    HasSpinGetzlerSymbol P x₀ b r₁ (w + 1)
      (fun v ↦ a v • (spinClifford P x₀ (b j₁) * spinClifford P x₀ (b j₂) * f v))
      (fun I x ↦
        fderiv ℝ a 0 (coordVec b x) * spinExtSymMul j₁ (spinExtSymMul j₂ S) I x) := by
  obtain ⟨h, hh_cd, hh_eq, hh_zero⟩ := exists_hadamard_getzlerDom_complex b hr₁ ha ha0
  have h2 := hasSpinGetzlerSymbol_clifford_mul j₁ (hasSpinGetzlerSymbol_clifford_mul j₂ hf)
  intro I₀
  obtain ⟨g, hg_cd, hg_eq, hg_zero⟩ := h2 I₀
  refine ⟨fun q ↦ h q * g q, hh_cd.mul hg_cd, fun u x hq ↦ ?_,
    fun x ↦ by dsimp only; rw [hh_zero, hg_zero]⟩
  dsimp only
  rw [spinCliffCoeff_smul_complex, hh_eq u x hq]
  have heq := hg_eq u x hq
  simp only [mul_assoc, Complex.real_smul, Complex.ofReal_pow] at heq ⊢
  calc
    (u : ℂ) ^ (w + 1) * ((u : ℂ) * (h (u, x) *
        spinCliffCoeff P x₀ b (spinMaskOfFinset I₀)
          (spinClifford P x₀ (b j₁) *
            (spinClifford P x₀ (b j₂) * f (coordVec b (u • x)))))) =
      h (u, x) * ((u : ℂ) ^ (w + 1 + 1) *
        spinCliffCoeff P x₀ b (spinMaskOfFinset I₀)
          (spinClifford P x₀ (b j₁) *
            (spinClifford P x₀ (b j₂) * f (coordVec b (u • x))))) := by
        rw [pow_succ]; ring
    _ = h (u, x) * ((u : ℂ) ^ I₀.card * g (u, x)) := by
        rw [heq]
    _ = (u : ℂ) ^ I₀.card * (h (u, x) * g (u, x)) := by ring

theorem hasSpinGetzlerSymbol_fderiv_basis {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)}
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    {w : ℕ} (a : Fin (4 * (k + 1)))
    {f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    (hf_cd : ContDiffOn ℝ ∞ (fun v ↦ (f v).restrictScalars ℝ) (Metric.ball 0 r₁))
    {S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : HasSpinGetzlerSymbol P x₀ b r₁ w f S) :
    HasSpinGetzlerSymbol P x₀ b r₁ (w + 1)
      (fun v ↦ spinCLMDeriv P x₀ f v (b a))
      (fun I x ↦ fderiv ℝ (S I) x (Pi.single a 1)) := by
  intro I₀
  obtain ⟨g, hg_cd, hg_eq, hg_zero⟩ := hf I₀
  let dg : ℝ × (Fin (4 * (k + 1)) → ℝ) → ℂ := fun q ↦ fderiv ℝ g q (0, Pi.single a 1)
  have hdg_cd : ContDiffOn ℝ ∞ dg (getzlerDom b r₁) :=
    (hg_cd.fderiv_of_isOpen (isOpen_getzlerDom b r₁) (by simp)).clm_apply contDiffOn_const
  let L : (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) →L[ℝ] ℂ :=
    spinCliffCoeffCLM P x₀ b (spinMaskOfFinset I₀)
  refine ⟨dg, hdg_cd, fun u x hq ↦ ?_, fun x ↦ ?_⟩
  · let γ : ℝ → ℝ × (Fin (4 * (k + 1)) → ℝ) := fun t ↦ (u, x + t • Pi.single a 1)
    have hγ0 : HasDerivAt γ (0, Pi.single a 1) (0 : ℝ) := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ u) (0 : ℝ) (0 : ℝ) := hasDerivAt_const (0 : ℝ) u
      have h2 : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single a 1) (Pi.single a 1) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a 1)).const_add x
      exact h1.prodMk h2
    have hdg0 : HasDerivAt (fun t : ℝ ↦ (u ^ I₀.card) • g (γ t))
        ((u ^ I₀.card) • dg (u, x)) (0 : ℝ) := by
      have hgd : HasFDerivAt g (fderiv ℝ g (u, x)) (γ (0 : ℝ)) := by
        simpa [γ] using
          ((hg_cd.contDiffAt ((isOpen_getzlerDom b r₁).mem_nhds hq)).differentiableAt
            (by simp)).hasFDerivAt
      exact (hgd.comp_hasDerivAt (0 : ℝ) hγ0).const_smul (u ^ I₀.card)
    have harg : HasDerivAt (fun t : ℝ ↦ coordVec b (u • (x + t • Pi.single a 1)))
        (u • b a) (0 : ℝ) := by
      have heq_fn : (fun t : ℝ ↦ coordVec b (u • (x + t • Pi.single a 1))) =
          fun t : ℝ ↦ coordVec b (u • x) + t • (u • b a) := by
        ext t
        rw [smul_add, coordVec_add, coordVec_smul, coordVec_smul, coordVec_smul,
          coordVec_single, smul_comm]
      rw [heq_fn]
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (u • b a)).const_add (coordVec b (u • x))
    have hq_ball : coordVec b (u • x) ∈ Metric.ball (0 : TangentSpace I x₀) r₁ := by
      rwa [getzlerDom_def, Set.mem_ofPred_eq] at hq
    have hfd : HasFDerivAt (fun v ↦ (f v).restrictScalars ℝ)
        (fderiv ℝ (fun v ↦ (f v).restrictScalars ℝ) (coordVec b (u • x)))
        (coordVec b (u • (x + (0 : ℝ) • Pi.single a 1))) := by
      simpa using ((hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hq_ball)).differentiableAt
        (by simp)).hasFDerivAt
    have hlhs : HasDerivAt
        (fun t : ℝ ↦
          (u ^ w) • L ((f (coordVec b (u • (x + t • Pi.single a 1)))).restrictScalars ℝ))
        ((u ^ (w + 1)) •
          L ((spinCLMDeriv P x₀ f (coordVec b (u • x)) (b a)).restrictScalars ℝ))
        (0 : ℝ) := by
      have h1 := ((L.hasFDerivAt.comp _ hfd).comp_hasDerivAt (0 : ℝ) harg).const_smul (u ^ w)
      refine h1.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, map_smul, smul_smul, pow_succ,
        spinCLMDeriv_restrictScalars]
    have hev : (fun t : ℝ ↦ (u ^ w) •
          L ((f (coordVec b (u • (x + t • Pi.single a 1)))).restrictScalars ℝ)) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ (u ^ I₀.card) • g (γ t)) := by
      have hopen : IsOpen {t : ℝ | γ t ∈ getzlerDom b r₁} :=
        (isOpen_getzlerDom b r₁).preimage (continuous_const.prodMk
          (continuous_const.add (continuous_id.smul continuous_const)))
      have h0mem : (0 : ℝ) ∈ {t : ℝ | γ t ∈ getzlerDom b r₁} := by simpa [γ] using hq
      filter_upwards [hopen.mem_nhds h0mem] with t ht
      simpa [L, spinCliffCoeffCLM_apply] using hg_eq u (x + t • Pi.single a 1) ht
    have huniq := hlhs.unique (hdg0.congr_of_eventuallyEq hev)
    dsimp only [L] at huniq
    rw [spinCliffCoeffCLM_apply] at huniq
    exact huniq
  · have hmem : ((0 : ℝ), x) ∈ getzlerDom b r₁ := mem_getzlerDom_zero_left b hr₁ x
    have hcomp : HasFDerivAt (fun y : Fin (4 * (k + 1)) → ℝ ↦ g (0, y))
        ((fderiv ℝ g (0, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (Fin (4 * (k + 1)) → ℝ))) x := by
      have hg0 : HasFDerivAt g (fderiv ℝ g (0, x)) (0, x) :=
        ((hg_cd.contDiffAt ((isOpen_getzlerDom b r₁).mem_nhds hmem)).differentiableAt
          (by simp)).hasFDerivAt
      have hinr : HasFDerivAt (fun y : Fin (4 * (k + 1)) → ℝ ↦ ((0 : ℝ), y))
          (ContinuousLinearMap.inr ℝ ℝ (Fin (4 * (k + 1)) → ℝ)) x :=
        (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
      exact hg0.comp x hinr
    have hfun : (fun y : Fin (4 * (k + 1)) → ℝ ↦ g (0, y)) = S I₀ := funext hg_zero
    rw [hfun] at hcomp
    simpa [dg] using
      (congrArg (fun T : (Fin (4 * (k + 1)) → ℝ) →L[ℝ] ℂ ↦ T (Pi.single a 1))
        hcomp.fderiv).symm

theorem hasSpinGetzlerSymbol_spinCliffCoeff_univ_zero_of_lt
    {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)}
    {r₁ : ℝ} (hr₁ : 0 < r₁) {w : ℕ} (hw : w < 4 * (k + 1))
    {f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : HasSpinGetzlerSymbol P x₀ b r₁ w f S) :
    spinCliffCoeff P x₀ b (spinMaskOfFinset Finset.univ) (f 0) = 0 := by
  obtain ⟨g, hg_cd, hg_eq, _⟩ := hf Finset.univ
  have hcont : ContinuousAt (fun u : ℝ ↦ (u ^ (4 * (k + 1) - w)) • g (u, 0)) 0 := by
    have hg0 : ContinuousAt (fun u : ℝ ↦ g (u, 0)) 0 :=
      (hg_cd.contDiffAt ((isOpen_getzlerDom b r₁).mem_nhds
        (mem_getzlerDom_zero_right b hr₁ 0))).continuousAt.comp
        (f := fun u : ℝ ↦ (u, (0 : Fin (4 * (k + 1)) → ℝ)))
        ((continuous_id (X := ℝ)).prodMk continuous_const).continuousAt
    exact (continuous_id.pow (4 * (k + 1) - w)).continuousAt.smul hg0
  have hev : (fun u : ℝ ↦ (u ^ (4 * (k + 1) - w)) • g (u, 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun _ ↦ spinCliffCoeff P x₀ b (spinMaskOfFinset Finset.univ) (f 0) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h1 := hg_eq u 0 (mem_getzlerDom_zero_right b hr₁ u)
    simp only [smul_zero, coordVec_zero, card_univ, Fintype.card_fin] at h1
    have hne : u ^ w ≠ 0 := pow_ne_zero w hu
    have hsplit : u ^ (4 * (k + 1)) = u ^ w * u ^ (4 * (k + 1) - w) := by
      rw [← pow_add, Nat.add_sub_of_le hw.le]
    rw [hsplit, mul_smul] at h1
    exact (smul_right_injective _ hne h1).symm
  have ht1 :
      Tendsto (fun u : ℝ ↦ (u ^ (4 * (k + 1) - w)) • g (u, 0)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : 4 * (k + 1) - w ≠ 0)] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun u : ℝ ↦ (u ^ (4 * (k + 1) - w)) • g (u, 0)) (𝓝[≠] 0)
      (𝓝 (spinCliffCoeff P x₀ b (spinMaskOfFinset Finset.univ) (f 0))) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique ht2 ht1

theorem hasSpinGetzlerSymbol_spinCliffCoeff_univ_zero_of_eq
    {P : SpinHermitianPair hD} {x₀ : M}
    {b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)}
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    {f : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    {S : Finset (Fin (4 * (k + 1))) → (Fin (4 * (k + 1)) → ℝ) → ℂ}
    (hf : HasSpinGetzlerSymbol P x₀ b r₁ (4 * (k + 1)) f S) :
    spinCliffCoeff P x₀ b (spinMaskOfFinset Finset.univ) (f 0) = S Finset.univ 0 := by
  obtain ⟨g, hg_cd, hg_eq, hg_zero⟩ := hf Finset.univ
  have hcont : ContinuousAt (fun u : ℝ ↦ g (u, 0)) 0 :=
    (hg_cd.contDiffAt ((isOpen_getzlerDom b r₁).mem_nhds
      (mem_getzlerDom_zero_right b hr₁ 0))).continuousAt.comp
      (f := fun u : ℝ ↦ (u, (0 : Fin (4 * (k + 1)) → ℝ)))
      ((continuous_id (X := ℝ)).prodMk continuous_const).continuousAt
  have hev : (fun u : ℝ ↦ g (u, 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun _ ↦ spinCliffCoeff P x₀ b (spinMaskOfFinset Finset.univ) (f 0) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h1 := hg_eq u 0 (mem_getzlerDom_zero_right b hr₁ u)
    simp only [smul_zero, coordVec_zero, card_univ, Fintype.card_fin] at h1
    exact (smul_right_injective _ (pow_ne_zero (4 * (k + 1)) hu) h1).symm
  have ht1 : Tendsto (fun u : ℝ ↦ g (u, 0)) (𝓝[≠] 0) (𝓝 (S Finset.univ 0)) := by
    simpa [hg_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun u : ℝ ↦ g (u, 0)) (𝓝[≠] 0)
      (𝓝 (spinCliffCoeff P x₀ b (spinMaskOfFinset Finset.univ) (f 0))) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique ht2 ht1

end HasSpinGetzlerCalculus

end IndexTheory

end
