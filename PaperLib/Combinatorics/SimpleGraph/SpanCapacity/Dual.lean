/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SpanCapacity.Basic

/-!
# Dual Marches of Patient Collision-Free Marches

Theory of the dual (vacancy) march $D_F$ associated to a patient collision-free march `F` on a
finite simple graph `G : SimpleGraph V`: existence (`PaperLib.SimpleGraph.dualMarch`), exact
complementarity at every stage, single-step mover–vacancy swap duality
(`PaperLib.SimpleGraph.IsDualMarch.mover_swap`), uniqueness up to initial indexing
(`PaperLib.SimpleGraph.dualMarchWith_unique`), involutivity
(`PaperLib.SimpleGraph.dualMarchWith_dualMarchWith`), and compatibility with reversal and
extension.

## Main definitions

- `PaperLib.SimpleGraph.IsDualMarch`, `PaperLib.SimpleGraph.dualMarchWith`,
  `PaperLib.SimpleGraph.dualMarch`.

## Main results

- `PaperLib.SimpleGraph.isDualMarch_def`, `PaperLib.SimpleGraph.isDualMarch_iff`,
  `PaperLib.SimpleGraph.dualMarchWith_zero`,
  `PaperLib.SimpleGraph.dualMarchWith_isDualMarch`,
  `PaperLib.SimpleGraph.dualMarch_isDualMarch`, `PaperLib.SimpleGraph.dualMarch_isPatientMarch`,
  `PaperLib.SimpleGraph.dualMarch_isCollisionFreeMarch`,
  `PaperLib.SimpleGraph.mem_marchStage_dualMarch`,
  `PaperLib.SimpleGraph.marchStage_dualMarch`.
- `PaperLib.SimpleGraph.IsDualMarch.mover_swap`, `PaperLib.SimpleGraph.dualMarchWith_unique`,
  `PaperLib.SimpleGraph.dualMarchWith_dualMarchWith`,
  `PaperLib.SimpleGraph.IsDualMarch.marchReverse`,
  `PaperLib.SimpleGraph.IsDualMarch.marchExtend`.

## References

- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  DOI `10.1007/978-3-662-70107-2`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- I. Banič and A. Taranenko, *Span of a graph: keeping the safety distance*, Discrete Math.
  Theor. Comput. Sci. 25 (2023), DOI `10.46298/dmtcs.9859`.
- A. Šubašić and T. Vojković, *Vertex spans of multilayered cycle and path graphs*, Axioms 13
  (2024), no. 4, 236, DOI `10.3390/axioms13040236`.
- D. Kornhauser, G. L. Miller, and P. G. Spirakis, *Coordinating pebble motion on graphs, the
  diameter of permutation groups, and applications*, Proc. 25th FOCS (1984), 241–250,
  DOI `10.1109/sfcs.1984.715921`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section DualMarch

variable {V : Type*} [Fintype V]

/-- Predicate expressing that `D` is a dual march to `F` on `G`: `D` is a patient
collision-free march of `|V| - p` agents whose stages complement `F`'s stages at every time. -/
@[expose] def IsDualMarch (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V)
    (D : Fin (Fintype.card V - p) → Fin (ℓ + 1) → V) : Prop :=
  IsPatientMarch G D ∧ IsCollisionFreeMarch G D ∧
    ∀ t : Fin (ℓ + 1), Disjoint (marchStage F t) (marchStage D t) ∧
      ∀ v : V, v ∈ marchStage F t ∨ v ∈ marchStage D t

theorem isDualMarch_def (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V)
    (D : Fin (Fintype.card V - p) → Fin (ℓ + 1) → V) :
    IsDualMarch G F D =
      (IsPatientMarch G D ∧ IsCollisionFreeMarch G D ∧
        ∀ t : Fin (ℓ + 1), Disjoint (marchStage F t) (marchStage D t) ∧
          ∀ v : V, v ∈ marchStage F t ∨ v ∈ marchStage D t) := rfl

@[grind =] theorem isDualMarch_iff (G : SimpleGraph V) {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) (D : Fin (Fintype.card V - p) → Fin (ℓ + 1) → V) :
    IsDualMarch G F D ↔
      IsPatientMarch G D ∧ IsCollisionFreeMarch G D ∧
        ∀ t : Fin (ℓ + 1), Disjoint (marchStage F t) (marchStage D t) ∧
          ∀ v : V, v ∈ marchStage F t ∨ v ∈ marchStage D t := Iff.rfl

private noncomputable def dualStep [DecidableEq V] {G : SimpleGraph V} {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) (hpat : IsPatientMarch G F)
    (g₀ : Fin (Fintype.card V - p) → V) : ℕ → Fin (Fintype.card V - p) → V
  | 0 => g₀
  | t + 1 =>
    let prev := dualStep F hpat g₀ t
    if ht : t < ℓ then
      let i := (hpat ⟨t, ht⟩).choose
      fun r ↦ if prev r = F i ⟨t + 1, by omega⟩ then F i ⟨t, by omega⟩ else prev r
    else prev

private lemma dualStep_succ_of_lt [DecidableEq V] {G : SimpleGraph V} {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) (hpat : IsPatientMarch G F)
    (g₀ : Fin (Fintype.card V - p) → V) {t : ℕ} (ht : t < ℓ) (r : Fin (Fintype.card V - p)) :
    dualStep F hpat g₀ (t + 1) r =
      let prev := dualStep F hpat g₀ t
      let i := (hpat ⟨t, ht⟩).choose
      if prev r = F i ⟨t + 1, by omega⟩ then F i ⟨t, by omega⟩ else prev r := by
  simp only [dualStep, ht, ↓reduceDIte]

/-- Canonical dual march constructed from a patient collision-free march `F` and an initial
indexing `g₀` of the vacant vertices at stage `0`. -/
noncomputable def dualMarchWith {G : SimpleGraph V} {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) (hpat : IsPatientMarch G F)
    (g₀ : Fin (Fintype.card V - p) ≃ {v : V // v ∉ marchStage F 0}) :
    Fin (Fintype.card V - p) → Fin (ℓ + 1) → V :=
  fun r t ↦ @dualStep V _ (Classical.decEq V) G p ℓ F hpat (fun k ↦ (g₀ k).1) t.val r

@[simp, grind =] theorem dualMarchWith_zero {G : SimpleGraph V} {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) (hpat : IsPatientMarch G F)
    (g₀ : Fin (Fintype.card V - p) ≃ {v : V // v ∉ marchStage F 0})
    (r : Fin (Fintype.card V - p)) :
    dualMarchWith F hpat g₀ r 0 = (g₀ r).1 := by
  simp [dualMarchWith, dualStep]

/-- Canonical dual march `D_F` of a patient collision-free march `F`. -/
noncomputable def dualMarch {G : SimpleGraph V} {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) (hpat : IsPatientMarch G F)
    (hcf : IsCollisionFreeMarch G F) :
    Fin (Fintype.card V - p) → Fin (ℓ + 1) → V :=
  dualMarchWith F hpat (by
    classical
    refine (Fintype.equivFinOfCardEq ?_).symm
    have hcard : Fintype.card {v : V // v ∉ marchStage F 0} =
        ((marchStage F 0)ᶜ : Finset V).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩, fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcard, Finset.card_compl, hcf.card_marchStage 0])

private lemma dualStep_inv [DecidableEq V] {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hpat : IsPatientMarch G F)
    (hcf : IsCollisionFreeMarch G F)
    (g₀ : Fin (Fintype.card V - p) ≃ {v : V // v ∉ marchStage F 0}) :
    ∀ t (ht : t ≤ ℓ),
      Function.Injective (dualStep F hpat (fun k ↦ (g₀ k).1) t) ∧
      ∀ r, dualStep F hpat (fun k ↦ (g₀ k).1) t r ∉ marchStage F ⟨t, Nat.lt_succ_of_le ht⟩ := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun a b hab ↦ g₀.injective (Subtype.ext hab), fun r ↦ ?_⟩
    simpa [dualStep] using (g₀ r).2
  | succ t ih =>
    intro ht
    obtain ⟨hinj, hnotmem⟩ := ih (Nat.le_of_succ_le ht)
    have htlt : t < ℓ := ht
    let i := (hpat ⟨t, htlt⟩).choose
    obtain ⟨hadj, hstay⟩ := (hpat ⟨t, htlt⟩).choose_spec
    have huv : F i ⟨t, by omega⟩ ≠ F i ⟨t + 1, by omega⟩ := hadj.ne
    have hu_notmem : F i ⟨t, by omega⟩ ∉ marchStage F ⟨t + 1, by omega⟩ := by
      rw [mem_marchStage]; rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji; exact huv hj.symm
      · have hinj_prev := (isCollisionFreeMarch_iff_injective G F).mp hcf |>.2 ⟨t, by omega⟩
        exact hji (hinj_prev ((hstay j hji).trans hj))
    refine ⟨fun a b hab ↦ ?_, fun r hr ↦ ?_⟩
    · simp only [dualStep_succ_of_lt F hpat _ htlt] at hab
      split_ifs at hab with ha hb
      · exact hinj (ha.trans hb.symm)
      · exact (hnotmem b (by rw [← hab, mem_marchStage]; exact ⟨i, rfl⟩)).elim
      · exact (hnotmem a (by rw [hab, mem_marchStage]; exact ⟨i, rfl⟩)).elim
      · exact hinj hab
    · simp only [dualStep_succ_of_lt F hpat _ htlt] at hr
      split_ifs at hr with hprev
      · exact hu_notmem hr
      · rw [mem_marchStage] at hr
        obtain ⟨j, hj⟩ := hr
        by_cases hji : j = i
        · subst hji; exact hprev hj.symm
        · exact hnotmem r (mem_marchStage.mpr ⟨j, (hstay j hji).trans hj⟩)

/-- `dualMarchWith` satisfies `IsDualMarch`. -/
theorem dualMarchWith_isDualMarch {G : SimpleGraph V} {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) (hpat : IsPatientMarch G F)
    (hcf : IsCollisionFreeMarch G F)
    (g₀ : Fin (Fintype.card V - p) ≃ {v : V // v ∉ marchStage F 0}) :
    IsDualMarch G F (dualMarchWith F hpat g₀) := by
  classical
  have hinv := @dualStep_inv V _ (Classical.decEq V) G p ℓ F hpat hcf g₀
  have hpatD : IsPatientMarch G (dualMarchWith F hpat g₀) := by
    intro t
    have htlt : t.val < ℓ := t.isLt
    let i := (hpat ⟨t.val, htlt⟩).choose
    obtain ⟨hadj, hstay⟩ := (hpat ⟨t.val, htlt⟩).choose_spec
    have hv_notmem : F i ⟨t.val + 1, by omega⟩ ∉ marchStage F ⟨t.val, by omega⟩ := by
      rw [mem_marchStage]; rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji; exact hadj.ne hj
      · exact hji (((isCollisionFreeMarch_iff_injective G F).mp hcf |>.2 ⟨t.val + 1, by omega⟩)
          ((hstay j hji).symm.trans hj))
    have hinj_t := (hinv t.val (Nat.le_of_lt htlt)).1
    have hnotmem_t := (hinv t.val (Nat.le_of_lt htlt)).2
    let stepT := @dualStep V _ (Classical.decEq V) G p ℓ F hpat (fun k ↦ (g₀ k).1) t.val
    have heq_set : Finset.univ.image stepT = (marchStage F ⟨t.val, by omega⟩)ᶜ := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_compl.mpr (hnotmem_t r)
      · rw [Finset.card_image_of_injective _ hinj_t, Finset.card_univ, Fintype.card_fin,
          Finset.card_compl, hcf.card_marchStage ⟨t.val, by omega⟩]
    have hmem_v : F i ⟨t.val + 1, by omega⟩ ∈ Finset.univ.image stepT := by
      rw [heq_set]; exact Finset.mem_compl.mpr hv_notmem
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem_v
    refine ⟨r, ?_, fun k hk ↦ ?_⟩
    · change stepT r = _ at hr
      simp only [dualMarchWith, Fin.val_castSucc, Fin.val_succ]
      rw [@dualStep_succ_of_lt V _ (Classical.decEq V) G p ℓ F hpat _ t.val htlt]
      change G.Adj (stepT r) (if stepT r = F i ⟨t.val + 1, _⟩ then F i ⟨t.val, _⟩ else stepT r)
      simp only [hr, ↓reduceIte]
      exact hadj.symm
    · change stepT r = _ at hr
      simp only [dualMarchWith, Fin.val_castSucc, Fin.val_succ]
      rw [@dualStep_succ_of_lt V _ (Classical.decEq V) G p ℓ F hpat _ t.val htlt]
      change stepT k = if stepT k = F i ⟨t.val + 1, _⟩ then F i ⟨t.val, _⟩ else stepT k
      split_ifs with hEq
      · exact (hk (hinj_t (hEq.trans hr.symm))).elim
      · rfl
  have hcfD : IsCollisionFreeMarch G (dualMarchWith F hpat g₀) :=
    (isCollisionFreeMarch_iff_injective G _).mpr
      ⟨hpatD.isWeakMarch, fun t ↦ (hinv t.val (Nat.le_of_lt_succ t.isLt)).1⟩
  refine ⟨hpatD, hcfD, fun t ↦ ?_⟩
  have hdisj : Disjoint (marchStage F t) (marchStage (dualMarchWith F hpat g₀) t) := by
    rw [Finset.disjoint_left]
    intro v hvF hvD
    obtain ⟨r, hr⟩ := mem_marchStage.mp hvD
    exact (hinv t.val (Nat.le_of_lt_succ t.isLt)).2 r
      (by simpa [dualMarchWith, ← hr] using hvF)
  refine ⟨hdisj, fun v ↦ ?_⟩
  have huniv : marchStage F t ∪ marchStage (dualMarchWith F hpat g₀) t = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hdisj, hcf.card_marchStage t, hcfD.card_marchStage t]
    have hle : p ≤ Fintype.card V := hcf.card_le
    omega
  exact Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ v)

/-- `dualMarch` satisfies `IsDualMarch`. -/
theorem dualMarch_isDualMarch {G : SimpleGraph V} {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) (hpat : IsPatientMarch G F)
    (hcf : IsCollisionFreeMarch G F) : IsDualMarch G F (dualMarch F hpat hcf) :=
  dualMarchWith_isDualMarch F hpat hcf _

theorem dualMarch_isPatientMarch {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hpat : IsPatientMarch G F)
    (hcf : IsCollisionFreeMarch G F) : IsPatientMarch G (dualMarch F hpat hcf) :=
  (dualMarch_isDualMarch F hpat hcf).1

theorem dualMarch_isCollisionFreeMarch {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hpat : IsPatientMarch G F)
    (hcf : IsCollisionFreeMarch G F) : IsCollisionFreeMarch G (dualMarch F hpat hcf) :=
  (dualMarch_isDualMarch F hpat hcf).2.1

theorem mem_marchStage_dualMarch {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hpat : IsPatientMarch G F)
    (hcf : IsCollisionFreeMarch G F) (t : Fin (ℓ + 1)) (v : V) :
    v ∈ marchStage (dualMarch F hpat hcf) t ↔ v ∉ marchStage F t := by
  obtain ⟨hdisj, hcov⟩ := (dualMarch_isDualMarch F hpat hcf).2.2 t
  exact ⟨fun hv hvF ↦ Finset.disjoint_left.mp hdisj hvF hv,
    fun hvF ↦ (hcov v).resolve_left hvF⟩

theorem marchStage_dualMarch [DecidableEq V] {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hpat : IsPatientMarch G F)
    (hcf : IsCollisionFreeMarch G F) (t : Fin (ℓ + 1)) :
    marchStage (dualMarch F hpat hcf) t = (marchStage F t)ᶜ := by
  ext v
  simp [mem_marchStage_dualMarch hpat hcf t v]

/-- Single-step correspondence between a mover of `F` and the unique mover of a dual march `D`:
if `F i t.castSucc = u` and `F i t.succ = v` with `u ≠ v`, then there is a unique dual agent
`r` with `D r t.castSucc = v` and `D r t.succ = u`, while all other dual agents stay put. -/
theorem IsDualMarch.mover_swap {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} {D : Fin (Fintype.card V - p) → Fin (ℓ + 1) → V}
    (hdual : IsDualMarch G F D) (hpat : IsPatientMarch G F)
    {t : Fin ℓ} {i : Fin p} (hne : F i t.castSucc ≠ F i t.succ) :
    ∃ r : Fin (Fintype.card V - p),
      D r t.castSucc = F i t.succ ∧ D r t.succ = F i t.castSucc ∧
      ∀ k : Fin (Fintype.card V - p), k ≠ r → D k t.succ = D k t.castSucc := by
  obtain ⟨hpatD, hcfD, hpart⟩ := hdual
  obtain ⟨i', _, hstay'⟩ := hpat t
  obtain rfl : i = i' := by_contra fun h ↦ hne (hstay' i h)
  obtain ⟨r, hadjD, hstayD⟩ := hpatD t
  have hr_cast : D r t.castSucc ∉ marchStage F t.castSucc := fun hm ↦
    Finset.disjoint_left.mp (hpart t.castSucc).1 hm (mem_marchStage.mpr ⟨r, rfl⟩)
  have hr_succ : D r t.succ ∉ marchStage F t.succ := fun hm ↦
    Finset.disjoint_left.mp (hpart t.succ).1 hm (mem_marchStage.mpr ⟨r, rfl⟩)
  have hcast_eq : D r t.castSucc = F i t.succ := by
    rcases (hpart t.succ).2 (D r t.castSucc) with hmF | hmD
    · obtain ⟨j, hj⟩ := mem_marchStage.mp hmF
      by_cases hji : j = i
      · subst hji; exact hj.symm
      · exact (hr_cast (mem_marchStage.mpr ⟨j, (hstay' j hji).trans hj⟩)).elim
    · obtain ⟨k, hk⟩ := mem_marchStage.mp hmD
      by_cases hkr : k = r
      · subst hkr; exact (hadjD.ne hk.symm).elim
      · have hinjD := (isCollisionFreeMarch_iff_injective G D).mp hcfD |>.2 t.castSucc
        exact (hkr (hinjD ((hstayD k hkr).trans hk))).elim
  have hsucc_eq : D r t.succ = F i t.castSucc := by
    rcases (hpart t.castSucc).2 (D r t.succ) with hmF | hmD
    · obtain ⟨j, hj⟩ := mem_marchStage.mp hmF
      by_cases hji : j = i
      · subst hji; exact hj.symm
      · exact (hr_succ (mem_marchStage.mpr ⟨j, (hstay' j hji).symm.trans hj⟩)).elim
    · obtain ⟨k, hk⟩ := mem_marchStage.mp hmD
      by_cases hkr : k = r
      · subst hkr; exact (hadjD.ne hk).elim
      · have hinjD := (isCollisionFreeMarch_iff_injective G D).mp hcfD |>.2 t.succ
        exact (hkr (hinjD ((hstayD k hkr).symm.trans hk))).elim
  exact ⟨r, hcast_eq, hsucc_eq, fun k hk ↦ (hstayD k hk).symm⟩

/-- Uniqueness of the dual march: any `D` satisfying `IsDualMarch G F D` agrees pointwise with
`dualMarchWith` starting from `D · 0`. -/
theorem dualMarchWith_unique {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hpat : IsPatientMarch G F) (hcf : IsCollisionFreeMarch G F)
    {D : Fin (Fintype.card V - p) → Fin (ℓ + 1) → V} (hD : IsDualMarch G F D) :
    ∃ g₀ : Fin (Fintype.card V - p) ≃ {v : V // v ∉ marchStage F 0},
      (∀ r, (g₀ r).1 = D r 0) ∧ D = dualMarchWith F hpat g₀ := by
  classical
  let g₀ : Fin (Fintype.card V - p) ≃ {v : V // v ∉ marchStage F 0} :=
    Equiv.ofBijective (fun r ↦ ⟨D r 0, fun hm ↦
      Finset.disjoint_left.mp (hD.2.2 0).1 hm (mem_marchStage.mpr ⟨r, rfl⟩)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦
        ((isCollisionFreeMarch_iff_injective G D).mp hD.2.1 |>.2 0) (congrArg Subtype.val hab),
        by
          have hc : Fintype.card {v : V // v ∉ marchStage F 0} =
              ((marchStage F 0)ᶜ : Finset V).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              ⟨fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩,
                fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [Fintype.card_fin, hc, Finset.card_compl, hcf.card_marchStage 0]⟩)
  refine ⟨g₀, fun _ ↦ rfl, ?_⟩
  ext r ⟨t, ht⟩
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    have htℓ : t < ℓ := Nat.lt_of_succ_lt_succ ht
    let t' : Fin ℓ := ⟨t, htℓ⟩
    let i := (hpat t').choose
    obtain ⟨hadj, _⟩ := (hpat t').choose_spec
    obtain ⟨s, hs_cast, hs_succ, hs_stay⟩ := hD.mover_swap hpat hadj.ne
    have hih_r : D r t'.castSucc = dualMarchWith F hpat g₀ r t'.castSucc := ih r _
    change D r t'.succ = @dualStep V _ (Classical.decEq V) G p ℓ F hpat (fun k ↦ (g₀ k).1)
      (t + 1) r
    rw [dualStep_succ_of_lt F hpat _ htℓ]
    change D r t'.succ =
      if dualMarchWith F hpat g₀ r t'.castSucc = F i t'.succ then F i t'.castSucc
      else dualMarchWith F hpat g₀ r t'.castSucc
    rw [← hih_r]
    by_cases hrs : r = s
    · subst hrs
      rw [hs_succ, hs_cast]
      split_ifs with hEq
      · rfl
      · exact absurd rfl hEq
    · have hne : D r t'.castSucc ≠ F i t'.succ := by
        rw [← hs_cast]
        exact fun heq ↦ hrs (((isCollisionFreeMarch_iff_injective G D).mp hD.2.1 |>.2 _) heq)
      simp only [hne, ↓reduceIte, hs_stay r hrs]

/-- The dual of the dual of a patient collision-free march (indexed by `F · 0`) recovers `F`. -/
theorem dualMarchWith_dualMarchWith {G : SimpleGraph V} {p ℓ : ℕ}
    (hp : p ≤ Fintype.card V)
    (F : Fin p → Fin (ℓ + 1) → V) (hpat : IsPatientMarch G F) (hcf : IsCollisionFreeMarch G F) :
    let D := dualMarch F hpat hcf
    have hcard : Fintype.card V - (Fintype.card V - p) = p := by omega
    let F' : Fin (Fintype.card V - (Fintype.card V - p)) → Fin (ℓ + 1) → V :=
      fun s t ↦ F ⟨s.val, Nat.lt_of_lt_of_eq s.isLt hcard⟩ t
    ∃ g₀ : Fin (Fintype.card V - (Fintype.card V - p)) ≃ {v : V // v ∉ marchStage D 0},
      dualMarchWith D (dualMarch_isDualMarch F hpat hcf).1 g₀ = F' := by
  intro D hcard F'
  have hD := dualMarch_isDualMarch F hpat hcf
  have hF' : IsDualMarch G D F' := by
    refine ⟨fun t ↦ ?_, (isCollisionFreeMarch_iff_injective G F').mpr
      ⟨fun i t ↦ hcf.1 ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hcard⟩ t,
        fun t a b hab ↦ Fin.ext ?_⟩, fun t ↦ ?_⟩
    · obtain ⟨i, hadj, hstay⟩ := hpat t
      refine ⟨⟨i.val, by omega⟩, hadj, fun j hj ↦
        hstay ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hcard⟩
          (fun h ↦ hj (Fin.ext (congrArg (@Fin.val p) h)))⟩
    · exact congrArg (@Fin.val p)
        ((isCollisionFreeMarch_iff_injective G F).mp hcf |>.2 t hab)
    · have hst : marchStage F' t = marchStage F t := by
        ext v; simp only [mem_marchStage, F']
        exact ⟨fun ⟨s, hs⟩ ↦ ⟨⟨s.val, Nat.lt_of_lt_of_eq s.isLt hcard⟩, hs⟩,
          fun ⟨s, hs⟩ ↦ ⟨⟨s.val, by omega⟩, hs⟩⟩
      rw [hst]
      exact ⟨(hD.2.2 t).1.symm, fun v ↦ (hD.2.2 t).2 v |>.symm⟩
  obtain ⟨g₀, _, hg₀⟩ := dualMarchWith_unique hD.1 hD.2.1 hF'
  exact ⟨g₀, hg₀.symm⟩

/-- Reversal preserves `IsDualMarch`. -/
theorem IsDualMarch.marchReverse {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} {D : Fin (Fintype.card V - p) → Fin (ℓ + 1) → V}
    (hdual : IsDualMarch G F D) :
    IsDualMarch G (PaperLib.SimpleGraph.marchReverse F) (PaperLib.SimpleGraph.marchReverse D) :=
  ⟨hdual.1.marchReverse, hdual.2.1.marchReverse, fun t ↦ by
    simpa only [marchStage_marchReverse] using hdual.2.2 t.rev⟩

/-- Extension preserves `IsDualMarch`. -/
theorem IsDualMarch.marchExtend {G : SimpleGraph V} {p ℓ₁ ℓ₂ : ℕ}
    {F₁ : Fin p → Fin (ℓ₁ + 1) → V} {F₂ : Fin p → Fin (ℓ₂ + 1) → V}
    {D₁ : Fin (Fintype.card V - p) → Fin (ℓ₁ + 1) → V}
    {D₂ : Fin (Fintype.card V - p) → Fin (ℓ₂ + 1) → V}
    (h1 : IsDualMarch G F₁ D₁) (h2 : IsDualMarch G F₂ D₂)
    (heqF : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0)
    (hcf₁ : IsCollisionFreeMarch G F₁) :
    have heqD : marchStage D₁ (Fin.last ℓ₁) = marchStage D₂ 0 := by
      ext x
      have hc : ∀ (t₁ : Fin (ℓ₁ + 1)) (t₂ : Fin (ℓ₂ + 1)),
          marchStage F₁ t₁ = marchStage F₂ t₂ →
          (x ∈ marchStage D₁ t₁ ↔ x ∈ marchStage D₂ t₂) := fun t₁ t₂ hF ↦ by
        have hmem := fun {A B : Finset V} (hd : Disjoint A B) (hc : ∀ v, v ∈ A ∨ v ∈ B) ↦
          (⟨fun hx hxA ↦ Finset.disjoint_left.mp hd hxA hx,
            fun hxA ↦ (hc x).resolve_left hxA⟩ : x ∈ B ↔ x ∉ A)
        rw [hmem (h1.2.2 t₁).1 (h1.2.2 t₁).2, hmem (h2.2.2 t₂).1 (h2.2.2 t₂).2, hF]
      exact hc (Fin.last ℓ₁) 0 heqF
    IsDualMarch G (PaperLib.SimpleGraph.marchExtend F₁ F₂ heqF)
      (PaperLib.SimpleGraph.marchExtend D₁ D₂ heqD) := by
  intro heqD
  refine ⟨h1.1.marchExtend heqD h2.1 ((isCollisionFreeMarch_iff_injective G D₁).mp h1.2.1 |>.2 _),
    h1.2.1.marchExtend heqD h2.2.1, fun t ↦ ?_⟩
  by_cases ht : t.val ≤ ℓ₁
  · have hsf : marchStage (PaperLib.SimpleGraph.marchExtend F₁ F₂ heqF) t =
        marchStage F₁ ⟨t.val, Nat.lt_succ_of_le ht⟩ := by
      ext v; simp only [mem_marchStage]
      refine ⟨fun ⟨s, hs⟩ ↦ ⟨s, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨s, ?_⟩⟩ <;>
        simpa [marchExtend_apply_le _ _ _ _ ht] using hs
    have hsd : marchStage (PaperLib.SimpleGraph.marchExtend D₁ D₂ heqD) t =
        marchStage D₁ ⟨t.val, Nat.lt_succ_of_le ht⟩ := by
      ext v; simp only [mem_marchStage]
      refine ⟨fun ⟨s, hs⟩ ↦ ⟨s, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨s, ?_⟩⟩ <;>
        simpa [marchExtend_apply_le _ _ _ _ ht] using hs
    rw [hsf, hsd]
    exact h1.2.2 ⟨t.val, Nat.lt_succ_of_le ht⟩
  · have hge : ℓ₁ ≤ t.val := by omega
    have hbijF := marchMatch_bijective heqF
      ((isCollisionFreeMarch_iff_injective G F₁).mp hcf₁ |>.2 _)
    have hbijD := marchMatch_bijective heqD
      ((isCollisionFreeMarch_iff_injective G D₁).mp h1.2.1 |>.2 _)
    have hsf : marchStage (PaperLib.SimpleGraph.marchExtend F₁ F₂ heqF) t =
        marchStage F₂ ⟨t.val - ℓ₁, by omega⟩ := by
      ext v; simp only [mem_marchStage]
      constructor
      · rintro ⟨s, hs⟩; rw [marchExtend_apply_ge _ _ _ _ hge] at hs; exact ⟨_, hs⟩
      · rintro ⟨k, hk⟩; obtain ⟨s, rfl⟩ := hbijF.surjective k
        refine ⟨s, ?_⟩; rw [marchExtend_apply_ge _ _ _ _ hge]; exact hk
    have hsd : marchStage (PaperLib.SimpleGraph.marchExtend D₁ D₂ heqD) t =
        marchStage D₂ ⟨t.val - ℓ₁, by omega⟩ := by
      ext v; simp only [mem_marchStage]
      constructor
      · rintro ⟨s, hs⟩; rw [marchExtend_apply_ge _ _ _ _ hge] at hs; exact ⟨_, hs⟩
      · rintro ⟨k, hk⟩; obtain ⟨s, rfl⟩ := hbijD.surjective k
        refine ⟨s, ?_⟩; rw [marchExtend_apply_ge _ _ _ _ hge]; exact hk
    rw [hsf, hsd]
    exact h2.2.2 ⟨t.val - ℓ₁, by omega⟩

end DualMarch

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `K₃`: the explicit dual march `![ ![2, 0] ]` is dual to
`![ ![0, 2], ![1, 1] ]`. -/
private theorem dualMarch_top_fin_three_witness :
    let F : Fin 2 → Fin 2 → Fin 3 := ![ ![0, 2], ![1, 1] ]
    let D : Fin (Fintype.card (Fin 3) - 2) → Fin 2 → Fin 3 :=
      fun i ↦ (![ ![2, 0] ] : Fin 1 → Fin 2 → Fin 3) (i.cast (by decide))
    IsDualMarch (⊤ : SimpleGraph (Fin 3)) F D := by
  intro F D
  let i₀ : Fin (Fintype.card (Fin 3) - 2) := ⟨0, by decide⟩
  have hpatD : IsPatientMarch (⊤ : SimpleGraph (Fin 3)) D := fun t ↦ by
    fin_cases t
    exact ⟨i₀, by decide, fun j hj ↦ (hj (Fin.ext (by
      have ha := j.isLt; simp only [Fintype.card_fin] at ha; change j.val = 0; omega))).elim⟩
  have hcfD : IsCollisionFreeMarch (⊤ : SimpleGraph (Fin 3)) D :=
    (isCollisionFreeMarch_iff_injective _ D).mpr
      ⟨hpatD.isWeakMarch, fun t a b _ ↦ Fin.ext (by
        have ha := a.isLt; have hb := b.isLt; simp only [Fintype.card_fin] at ha hb; omega)⟩
  refine ⟨hpatD, hcfD, fun t ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · rw [Finset.disjoint_left]; intro v hvF hvD
    obtain ⟨i, hi⟩ := mem_marchStage.mp hvF
    obtain ⟨j, hj⟩ := mem_marchStage.mp hvD
    have hj0 : j = i₀ := Fin.ext (by
      have ha := j.isLt; simp only [Fintype.card_fin] at ha; change j.val = 0; omega)
    subst hj0
    fin_cases t <;> fin_cases i
    · change (0 : Fin 3) = v at hi; change (2 : Fin 3) = v at hj
      exact absurd (hi.trans hj.symm) (by decide)
    · change (1 : Fin 3) = v at hi; change (2 : Fin 3) = v at hj
      exact absurd (hi.trans hj.symm) (by decide)
    · change (2 : Fin 3) = v at hi; change (0 : Fin 3) = v at hj
      exact absurd (hi.trans hj.symm) (by decide)
    · change (1 : Fin 3) = v at hi; change (0 : Fin 3) = v at hj
      exact absurd (hi.trans hj.symm) (by decide)
  · simp only [mem_marchStage]
    fin_cases t <;> fin_cases v
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨i₀, rfl⟩
    · exact Or.inr ⟨i₀, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨0, rfl⟩

/-- Negative sharpness witness on `K₃`: a constant vacancy `![ ![2, 2] ]` fails `IsDualMarch`
when `F` moves onto `2`. -/
private theorem not_isDualMarch_top_fin_three_witness :
    let F : Fin 2 → Fin 2 → Fin 3 := ![ ![0, 2], ![1, 1] ]
    let Dbad : Fin (Fintype.card (Fin 3) - 2) → Fin 2 → Fin 3 :=
      fun i ↦ (![ ![2, 2] ] : Fin 1 → Fin 2 → Fin 3) (i.cast (by decide))
    ¬ IsDualMarch (⊤ : SimpleGraph (Fin 3)) F Dbad := by
  intro F Dbad h
  let i₀ : Fin (Fintype.card (Fin 3) - 2) := ⟨0, by decide⟩
  have hdisj := (h.2.2 1).1
  rw [Finset.disjoint_left] at hdisj
  exact hdisj (mem_marchStage.mpr ⟨0, rfl⟩) (mem_marchStage.mpr ⟨i₀, rfl⟩)

end Witnesses

end PaperLib.SimpleGraph
