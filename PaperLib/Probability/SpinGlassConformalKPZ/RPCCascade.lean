module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleCRP

import PaperLib.Probability.SpinGlassConformalKPZ.RuelleCRPApprox

/-!
# Chinese Restaurant Process Insertion Sum Identities

Proves embedding invariance of `crpRaw` / `crpProb`, exact total and tail insertion-sum
identities (`crpExtSum_eq_card` and `crpExtTailSum_eq`) for `crpInsertCoeff`, the two-replica
CDF formula `crpProb_pair_lt`, and the one-step Ghirlanda–Guerra identity on `Fin (n + 1)`.
-/

@[expose] public section

open Filter Finset Set

namespace ProbabilityTheory

private lemma ite_true_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private lemma ite_false_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

section CRPMapEmb

private lemma isUltrametricOn_map_emb {V W : Type*} {k : ℕ}
    (e : V ↪ W) (S : Finset V) (d : W → W → Fin (k + 1)) :
    IsUltrametricOn (S.map e) d ↔ IsUltrametricOn S (fun u v ↦ d (e u) (e v)) := by
  rw [isUltrametricOn_iff, isUltrametricOn_iff]
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨hsym, hdiag, htri⟩
    refine ⟨fun u hu v hv ↦ hsym _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩,
      fun u hu ↦ hdiag _ ⟨u, hu, rfl⟩,
      fun u hu w hw v hv ↦ htri _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩⟩
  · rintro ⟨hsym, hdiag, htri⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact hsym u hu v hv
    · rintro _ ⟨u, hu, rfl⟩; exact hdiag u hu
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩; exact htri u hu w hw v hv

private lemma level0Class_map_emb {V W : Type*} {k : ℕ}
    (e : V ↪ W) (S : Finset V) (d : W → W → Fin (k + 2)) (u : V) :
    level0Class (S.map e) d (e u) =
      (by classical exact (level0Class S (fun a b ↦ d (e a) (e b)) u).map e) := by
  classical
  ext w
  simp only [level0Class_def, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, h⟩
    exact ⟨v, ⟨hv, h⟩, rfl⟩
  · rintro ⟨v, ⟨hv, h⟩, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, h⟩

private lemma level0Blocks_map_emb {V W : Type*} [DecidableEq V] [DecidableEq W] {k : ℕ}
    (e : V ↪ W) (S : Finset V) (d : W → W → Fin (k + 2)) :
    level0Blocks (S.map e) d =
      (level0Blocks S (fun a b ↦ d (e a) (e b))).image (Finset.map e) := by
  ext T
  simp only [level0Blocks_def, Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨level0Class S (fun a b ↦ d (e a) (e b)) u, ⟨u, hu, rfl⟩, ?_⟩
    rw [level0Class_map_emb e S d u]
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨e u, ⟨u, hu, rfl⟩, ?_⟩
    rw [level0Class_map_emb e S d u]

private lemma topBlockCount_map_emb {V W : Type*} [DecidableEq V] [DecidableEq W] :
    ∀ {k : ℕ} (e : V ↪ W) (S : Finset V) (d : W → W → Fin (k + 1)),
      topBlockCount k (S.map e) d = topBlockCount k S (fun a b ↦ d (e a) (e b))
  | 0, e, S, _ => by simp [topBlockCount, Finset.card_map]
  | _ + 1, e, S, d => by
    simp only [topBlockCount, level0Blocks_map_emb]
    exact Finset.card_image_of_injective _ (Finset.map_injective e)

private lemma crpRaw_map_emb {V W : Type*} [DecidableEq V] [DecidableEq W] :
    ∀ {k : ℕ} (m : Fin k → ℝ) (e : V ↪ W) (S : Finset V) (d : W → W → Fin (k + 1)),
      crpRaw k m (S.map e) d = crpRaw k m S (fun a b ↦ d (e a) (e b))
  | 0, _, e, S, _ => by simp [crpRaw, Finset.card_map]
  | k + 1, m, e, S, d => by
    dsimp only [crpRaw]
    have hblocks := level0Blocks_map_emb e S d
    have hinj : Function.Injective (Finset.map e) := Finset.map_injective e
    have hcard : (level0Blocks (S.map e) d).card =
        (level0Blocks S (fun a b ↦ d (e a) (e b))).card := by
      rw [hblocks, Finset.card_image_of_injective _ hinj]
    rw [hcard, hblocks, Finset.prod_image fun _ _ _ _ h ↦ hinj h]
    congr 1
    refine Finset.prod_congr rfl fun T _ ↦ ?_
    have htop := topBlockCount_map_emb e T (depthDrop d)
    have hraw := crpRaw_map_emb (fun r ↦ m r.succ) e T (depthDrop d)
    change (crpBlockFactor (m 0 / topWeight k (fun r ↦ m r.succ))
          (topBlockCount k (T.map e) (depthDrop d)) /
        ((topBlockCount k (T.map e) (depthDrop d) - 1).factorial : ℝ)) *
        crpRaw k (fun r ↦ m r.succ) (T.map e) (depthDrop d) =
      (crpBlockFactor (m 0 / topWeight k (fun r ↦ m r.succ))
          (topBlockCount k T (depthDrop (fun a b ↦ d (e a) (e b)))) /
        ((topBlockCount k T (depthDrop (fun a b ↦ d (e a) (e b))) - 1).factorial : ℝ)) *
        crpRaw k (fun r ↦ m r.succ) T (depthDrop (fun a b ↦ d (e a) (e b)))
    rw [htop, hraw]
    rfl

private lemma crpProb_map_emb {V W : Type*} [DecidableEq V] [DecidableEq W] {k : ℕ}
    (m : Fin k → ℝ) (e : V ↪ W) (S : Finset V) (d : W → W → Fin (k + 1)) :
    crpProb k m (S.map e) d = crpProb k m S (fun a b ↦ d (e a) (e b)) := by
  rw [crpProb_def, crpProb_def]
  simp only [isUltrametricOn_map_emb, Finset.card_map, crpRaw_map_emb]

private lemma crpProb_congr {V : Type*} [DecidableEq V] {k : ℕ} (m : Fin k → ℝ) (S : Finset V)
    {d₁ d₂ : V → V → Fin (k + 1)} (h : ∀ u ∈ S, ∀ v ∈ S, d₁ u v = d₂ u v) :
    crpProb k m S d₁ = crpProb k m S d₂ := by
  let e : S ↪ V := Function.Embedding.subtype _
  have hmap : S.attach.map e = S := by ext x; simp [e]
  have heq : (fun a b : S ↦ d₁ (e a) (e b)) = fun a b : S ↦ d₂ (e a) (e b) := by
    funext a b; exact h a.1 a.2 b.1 b.2
  rw [← hmap, crpProb_map_emb, crpProb_map_emb, heq]

private lemma level0Blocks_congr {V : Type*} [DecidableEq V] {k : ℕ} (T : Finset V)
    {d₁ d₂ : V → V → Fin (k + 2)} (h : ∀ u ∈ T, ∀ v ∈ T, d₁ u v = d₂ u v) :
    level0Blocks T d₁ = level0Blocks T d₂ := by
  ext W
  simp only [level0Blocks_def, level0Class_def, Finset.mem_image]
  refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
  rw [Finset.filter_congr fun v hv ↦ by rw [h u hu v hv]]

private lemma crpInsertCoeff_succ_eq {V : Type*} [DecidableEq V] (k : ℕ)
    (m : Fin (k + 1) → ℝ) (S : Finset V) (v₀ : V) (d : V → V → Fin (k + 2)) :
    crpInsertCoeff (k + 1) m S v₀ d =
      let T₀ := S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)
      if T₀ = ∅ then ((level0Blocks S d).card : ℝ) * m 0
      else if ∀ u ∈ T₀, depthDrop d u v₀ = 0 then
        (topBlockCount k T₀ (depthDrop d) : ℝ) * topWeight k (fun r ↦ m r.succ) - m 0
      else crpInsertCoeff k (fun r ↦ m r.succ) T₀ v₀ (depthDrop d) := rfl

end CRPMapEmb

section CRPInsertionSum

/-- Extend a depth matrix `d₀` on `S` to `insert v₀ S` using distances `c : S → Fin (k + 1)`
to the newly inserted vertex `v₀`. -/
def crpExtDepth {V : Type*} [DecidableEq V] {k : ℕ} (d₀ : V → V → Fin (k + 1))
    (v₀ : V) (S : Finset V) (c : S → Fin (k + 1)) (u v : V) : Fin (k + 1) :=
  if hu : u ∈ S then
    if _hv : v ∈ S then d₀ u v
    else if v = v₀ then c ⟨u, hu⟩ else Fin.last k
  else if u = v₀ then
    if _hv : v ∈ S then c ⟨v, _hv⟩ else Fin.last k
  else Fin.last k

@[simp]
lemma crpExtDepth_mem_mem {V : Type*} [DecidableEq V] {k : ℕ} (d₀ : V → V → Fin (k + 1))
    (v₀ : V) (S : Finset V) (c : S → Fin (k + 1)) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    crpExtDepth d₀ v₀ S c u v = d₀ u v := by
  simp [crpExtDepth, hu, hv]

@[simp]
lemma crpExtDepth_mem_v₀ {V : Type*} [DecidableEq V] {k : ℕ} (d₀ : V → V → Fin (k + 1))
    {v₀ : V} {S : Finset V} (hv₀ : v₀ ∉ S) (c : S → Fin (k + 1)) {u : V} (hu : u ∈ S) :
    crpExtDepth d₀ v₀ S c u v₀ = c ⟨u, hu⟩ := by
  simp [crpExtDepth, hu, hv₀]

@[simp]
lemma crpExtDepth_v₀_mem {V : Type*} [DecidableEq V] {k : ℕ} (d₀ : V → V → Fin (k + 1))
    {v₀ : V} {S : Finset V} (hv₀ : v₀ ∉ S) (c : S → Fin (k + 1)) {v : V} (hv : v ∈ S) :
    crpExtDepth d₀ v₀ S c v₀ v = c ⟨v, hv⟩ := by
  simp [crpExtDepth, hv₀, hv]

@[simp]
lemma crpExtDepth_v₀_v₀ {V : Type*} [DecidableEq V] {k : ℕ} (d₀ : V → V → Fin (k + 1))
    {v₀ : V} {S : Finset V} (hv₀ : v₀ ∉ S) (c : S → Fin (k + 1)) :
    crpExtDepth d₀ v₀ S c v₀ v₀ = Fin.last k := by
  simp [crpExtDepth, hv₀]

lemma isUltrametricOn_crpExtDepth_iff {V : Type*} [DecidableEq V] {k : ℕ}
    {d₀ : V → V → Fin (k + 1)} {v₀ : V} {S : Finset V} (hv₀ : v₀ ∉ S)
    (hd₀ : IsUltrametricOn S d₀) (c : S → Fin (k + 1)) :
    IsUltrametricOn (insert v₀ S) (crpExtDepth d₀ v₀ S c) ↔
      ∀ u v : S, min (c u) (c v) ≤ d₀ u.1 v.1 ∧ min (c u) (d₀ u.1 v.1) ≤ c v := by
  constructor
  · intro h u v
    have hu : u.1 ∈ insert v₀ S := Finset.mem_insert_of_mem u.2
    have hv : v.1 ∈ insert v₀ S := Finset.mem_insert_of_mem v.2
    have hv₀_in : v₀ ∈ insert v₀ S := Finset.mem_insert_self v₀ S
    have h1 := h.2.2 u.1 hu v₀ hv₀_in v.1 hv
    have h2 := h.2.2 v₀ hv₀_in u.1 hu v.1 hv
    simp only [crpExtDepth_mem_v₀ d₀ hv₀ c u.2, crpExtDepth_v₀_mem d₀ hv₀ c v.2,
      crpExtDepth_mem_mem d₀ v₀ S c u.2 v.2, crpExtDepth_v₀_mem d₀ hv₀ c u.2] at h1 h2
    exact ⟨h1, h2⟩
  · intro hc
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv
      rcases Finset.mem_insert.mp hu with hu_eq | huS <;>
        rcases Finset.mem_insert.mp hv with hv_eq | hvS
      · rw [hu_eq, hv_eq]
      · rw [hu_eq, crpExtDepth_v₀_mem d₀ hv₀ c hvS, crpExtDepth_mem_v₀ d₀ hv₀ c hvS]
      · rw [hv_eq, crpExtDepth_mem_v₀ d₀ hv₀ c huS, crpExtDepth_v₀_mem d₀ hv₀ c huS]
      · rw [crpExtDepth_mem_mem d₀ v₀ S c huS hvS, crpExtDepth_mem_mem d₀ v₀ S c hvS huS]
        exact hd₀.1 u huS v hvS
    · intro u hu
      rcases Finset.mem_insert.mp hu with hu_eq | huS
      · rw [hu_eq]; exact crpExtDepth_v₀_v₀ d₀ hv₀ c
      · rw [crpExtDepth_mem_mem d₀ v₀ S c huS huS]; exact hd₀.2.1 u huS
    · intro u hu w hw v hv
      rcases Finset.mem_insert.mp hu with hu_eq | huS <;>
        rcases Finset.mem_insert.mp hw with hw_eq | hwS <;>
        rcases Finset.mem_insert.mp hv with hv_eq | hvS
      · rw [hu_eq, hw_eq, hv_eq]; exact min_le_left _ _
      · rw [hu_eq, hw_eq, crpExtDepth_v₀_v₀ d₀ hv₀ c,
          crpExtDepth_v₀_mem d₀ hv₀ c hvS]
        exact min_le_right _ _
      · rw [hu_eq, hv_eq, crpExtDepth_v₀_mem d₀ hv₀ c hwS,
          crpExtDepth_mem_v₀ d₀ hv₀ c hwS, crpExtDepth_v₀_v₀ d₀ hv₀ c]
        exact Fin.le_last _
      · rw [hu_eq, crpExtDepth_v₀_mem d₀ hv₀ c hwS,
          crpExtDepth_mem_mem d₀ v₀ S c hwS hvS,
          crpExtDepth_v₀_mem d₀ hv₀ c hvS]
        exact (hc ⟨w, hwS⟩ ⟨v, hvS⟩).2
      · rw [hw_eq, hv_eq, crpExtDepth_mem_v₀ d₀ hv₀ c huS,
          crpExtDepth_v₀_v₀ d₀ hv₀ c]
        exact min_le_left _ _
      · rw [hw_eq, crpExtDepth_mem_v₀ d₀ hv₀ c huS, crpExtDepth_v₀_mem d₀ hv₀ c hvS,
          crpExtDepth_mem_mem d₀ v₀ S c huS hvS]
        exact (hc ⟨u, huS⟩ ⟨v, hvS⟩).1
      · rw [hv_eq, crpExtDepth_mem_mem d₀ v₀ S c huS hwS,
          crpExtDepth_mem_v₀ d₀ hv₀ c hwS, crpExtDepth_mem_v₀ d₀ hv₀ c huS]
        have hmin := (hc ⟨w, hwS⟩ ⟨u, huS⟩).2
        rw [hd₀.1 w hwS u huS, min_comm] at hmin
        exact hmin
      · rw [crpExtDepth_mem_mem d₀ v₀ S c huS hwS,
          crpExtDepth_mem_mem d₀ v₀ S c hwS hvS,
          crpExtDepth_mem_mem d₀ v₀ S c huS hvS]
        exact hd₀.2.2 u huS w hwS v hvS

/-- Sum of CRP insertion coefficients over all ultrametric extensions of `d₀` to `v₀`. -/
noncomputable def crpExtSum {V : Type*} [DecidableEq V] (k : ℕ) (m : Fin k → ℝ)
    (S : Finset V) (v₀ : V) (d₀ : V → V → Fin (k + 1)) : ℝ :=
  ∑ c : S → Fin (k + 1),
    if IsUltrametricOn (insert v₀ S) (crpExtDepth d₀ v₀ S c) then
      crpInsertCoeff k m S v₀ (crpExtDepth d₀ v₀ S c)
    else 0

/-- Sum of CRP insertion coefficients over ultrametric extensions with depth `≥ r` to `u₀`. -/
noncomputable def crpExtTailSum {V : Type*} [DecidableEq V] (k : ℕ) (m : Fin k → ℝ)
    (S : Finset V) (v₀ : V) (d₀ : V → V → Fin (k + 1)) (u₀ : S) (r : ℕ) : ℝ :=
  ∑ c : S → Fin (k + 1),
    if IsUltrametricOn (insert v₀ S) (crpExtDepth d₀ v₀ S c) ∧ r ≤ (c u₀ : ℕ) then
      crpInsertCoeff k m S v₀ (crpExtDepth d₀ v₀ S c)
    else 0

private noncomputable def crpExtMaskSum {V : Type*} [DecidableEq V] (k : ℕ) (m : Fin k → ℝ)
    (S : Finset V) (v₀ : V) (d₀ : V → V → Fin (k + 1))
    (P : (S → Fin (k + 1)) → Prop) [DecidablePred P] : ℝ :=
  ∑ c : S → Fin (k + 1),
    if IsUltrametricOn (insert v₀ S) (crpExtDepth d₀ v₀ S c) ∧ P c then
      crpInsertCoeff k m S v₀ (crpExtDepth d₀ v₀ S c)
    else 0

private def liftExt {V : Type*} [DecidableEq V] {k : ℕ} (S B : Finset V)
    (c' : B → Fin (k + 1)) (u : S) : Fin (k + 2) :=
  if hu : u.1 ∈ B then (c' ⟨u.1, hu⟩).succ else 0

private lemma isUltrametricOn_liftExt_iff {V : Type*} [DecidableEq V] {k : ℕ}
    {S B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ S) {d₀ : V → V → Fin (k + 2)}
    (hd₀ : IsUltrametricOn S d₀) (hB : B ∈ level0Blocks S d₀) (c' : B → Fin (k + 1)) :
    IsUltrametricOn (insert v₀ S) (crpExtDepth d₀ v₀ S (liftExt S B c')) ↔
      IsUltrametricOn (insert v₀ B) (crpExtDepth (depthDrop d₀) v₀ B c') := by
  have hBsub : B ⊆ S := mem_level0Blocks_subset hB
  have hv₀B : v₀ ∉ B := fun h ↦ hv₀ (hBsub h)
  have hdB : IsUltrametricOn B (depthDrop d₀) := isUltrametricOn_depthDrop hd₀ hB
  rw [isUltrametricOn_crpExtDepth_iff hv₀ hd₀, isUltrametricOn_crpExtDepth_iff hv₀B hdB]
  constructor
  · intro h u v
    have huS : u.1 ∈ S := hBsub u.2
    have hvS : v.1 ∈ S := hBsub v.2
    obtain ⟨h1, h2⟩ := h ⟨u.1, huS⟩ ⟨v.1, hvS⟩
    have hduv := d_eq_succ_depthDrop_of_mem_block hd₀ hB u.2 v.2
    simp only [liftExt, u.2, v.2, ↓reduceDIte] at h1 h2
    rw [hduv] at h1 h2
    constructor
    · rw [min_le_iff] at h1 ⊢
      exact h1.imp Fin.succ_le_succ_iff.mp Fin.succ_le_succ_iff.mp
    · rw [min_le_iff] at h2 ⊢
      exact h2.imp Fin.succ_le_succ_iff.mp Fin.succ_le_succ_iff.mp
  · intro hc u v
    by_cases huB : u.1 ∈ B <;> by_cases hvB : v.1 ∈ B
    · obtain ⟨h1, h2⟩ := hc ⟨u.1, huB⟩ ⟨v.1, hvB⟩
      have hduv := d_eq_succ_depthDrop_of_mem_block hd₀ hB huB hvB
      simp only [liftExt, huB, hvB, ↓reduceDIte]
      rw [hduv]
      constructor
      · rw [min_le_iff]
        exact (min_le_iff.mp h1).imp Fin.succ_le_succ_iff.mpr Fin.succ_le_succ_iff.mpr
      · rw [min_le_iff]
        exact (min_le_iff.mp h2).imp Fin.succ_le_succ_iff.mpr Fin.succ_le_succ_iff.mpr
    · have hB_v : level0Class S d₀ v.1 ∈ level0Blocks S d₀ := Finset.mem_image_of_mem _ v.2
      have hne : B ≠ level0Class S d₀ v.1 := fun heq ↦
        hvB (heq ▸ mem_level0Class_self hd₀ v.2)
      have hd0 : d₀ u.1 v.1 = 0 :=
        d_eq_zero_of_ne_block hd₀ hB hB_v hne huB (mem_level0Class_self hd₀ v.2)
      simp [liftExt, huB, hvB, hd0]
    · have hB_u : level0Class S d₀ u.1 ∈ level0Blocks S d₀ := Finset.mem_image_of_mem _ u.2
      have hne : level0Class S d₀ u.1 ≠ B := fun heq ↦
        huB (heq ▸ mem_level0Class_self hd₀ u.2)
      have hd0 : d₀ u.1 v.1 = 0 :=
        d_eq_zero_of_ne_block hd₀ hB_u hB hne (mem_level0Class_self hd₀ u.2) hvB
      simp [liftExt, huB, hvB, hd0]
    · simp [liftExt, huB, hvB]

private lemma crpExtMaskSum_succ_decomp {V : Type*} [DecidableEq V] {k : ℕ}
    (m : Fin (k + 1) → ℝ) {S : Finset V} {v₀ : V} (hv₀ : v₀ ∉ S)
    {d₀ : V → V → Fin (k + 2)} (hd₀ : IsUltrametricOn S d₀)
    (P : (S → Fin (k + 2)) → Prop) [DecidablePred P] :
    crpExtMaskSum (k + 1) m S v₀ d₀ P =
      (if P (fun _ ↦ 0) then ((level0Blocks S d₀).card : ℝ) * m 0 else 0) +
      ∑ B ∈ level0Blocks S d₀, ∑ c' : B → Fin (k + 1),
        if IsUltrametricOn (insert v₀ B) (crpExtDepth (depthDrop d₀) v₀ B c') ∧
            P (liftExt S B c') then
          crpInsertCoeff (k + 1) m S v₀ (crpExtDepth d₀ v₀ S (liftExt S B c'))
        else 0 := by
  let c0 : S → Fin (k + 2) := fun _ ↦ 0
  have hc0_ultra : IsUltrametricOn (insert v₀ S) (crpExtDepth d₀ v₀ S c0) := by
    rw [isUltrametricOn_crpExtDepth_iff hv₀ hd₀]
    intro u v; simp [c0]
  have hc0_T₀ : (S.filter fun u ↦ 1 ≤ (crpExtDepth d₀ v₀ S c0 u v₀ : ℕ)) = ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hu; simp [crpExtDepth_mem_v₀ d₀ hv₀ c0 hu, c0]
  have hc0_coeff : crpInsertCoeff (k + 1) m S v₀ (crpExtDepth d₀ v₀ S c0) =
      ((level0Blocks S d₀).card : ℝ) * m 0 := by
    rw [crpInsertCoeff_succ_eq]
    dsimp only
    rw [hc0_T₀, ite_eq_left_of_eq_true _ _ (eq_true rfl), level0Blocks_congr S fun u hu v hv ↦
      crpExtDepth_mem_mem d₀ v₀ S c0 hu hv]
  let F : (S → Fin (k + 2)) → ℝ := fun c ↦
    if IsUltrametricOn (insert v₀ S) (crpExtDepth d₀ v₀ S c) ∧ P c then
      crpInsertCoeff (k + 1) m S v₀ (crpExtDepth d₀ v₀ S c)
    else 0
  change ∑ c : S → Fin (k + 2), F c = _
  rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ c0)]
  have hfirst : F c0 =
      if P (fun _ ↦ 0) then ((level0Blocks S d₀).card : ℝ) * m 0 else 0 := by
    dsimp only [F]
    by_cases hP : P c0
    · have hP' : P (fun _ ↦ 0) := hP
      simp only [hc0_ultra, hP, and_self, ↓reduceIte, hc0_coeff]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hP' h).symm
    · have hc0' : ¬ P (fun _ ↦ 0) := hP
      simp only [hc0_ultra, hP, and_false, ↓reduceIte]
      exact (ite_eq_right_iff.mpr fun ht ↦ (hc0' ht).elim).symm
  rw [hfirst]
  congr 1
  let imgB (B : Finset V) : Finset (S → Fin (k + 2)) :=
    Finset.univ.image (liftExt S B)
  let U : Finset (S → Fin (k + 2)) := (level0Blocks S d₀).biUnion imgB
  have hU_sub : U ⊆ Finset.univ.erase c0 := by
    intro c hc
    rw [Finset.mem_biUnion] at hc
    rcases hc with ⟨B, hB, hcB⟩
    rw [Finset.mem_image] at hcB
    rcases hcB with ⟨c', _, rfl⟩
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    obtain ⟨u₀, hu₀⟩ := mem_level0Blocks_nonempty hd₀ hB
    have hu₀S : u₀ ∈ S := mem_level0Blocks_subset hB hu₀
    intro heq
    have hval := congrArg (fun f ↦ f ⟨u₀, hu₀S⟩) heq
    simp only [liftExt, hu₀, ↓reduceDIte, c0] at hval
    exact Fin.succ_ne_zero _ hval
  have hzero_out : ∀ c ∈ Finset.univ.erase c0, c ∉ U → F c = 0 := by
    intro c hc hcU
    rw [Finset.mem_erase] at hc
    dsimp only [F]
    by_cases hultra : IsUltrametricOn (insert v₀ S) (crpExtDepth d₀ v₀ S c)
    · exfalso
      have hne : ∃ u₀ : S, c u₀ ≠ 0 := by
        by_contra hnot
        push Not at hnot
        exact hc.1 (funext hnot)
      obtain ⟨u₀, hu₀⟩ := hne
      let B := level0Class S d₀ u₀.1
      have hB : B ∈ level0Blocks S d₀ := Finset.mem_image_of_mem _ u₀.2
      have hB_iff (v : S) : v.1 ∈ B ↔ c v ≠ 0 := by
        have hultra_c := (isUltrametricOn_crpExtDepth_iff hv₀ hd₀ c).mp hultra
        constructor
        · intro hvB
          have hd1 : 1 ≤ (d₀ u₀.1 v.1 : ℕ) := (Finset.mem_filter.mp hvB).2
          have hu1 : 1 ≤ (c u₀ : ℕ) := Nat.pos_of_ne_zero fun h ↦ hu₀ (Fin.ext h)
          have h2 := (hultra_c u₀ v).2
          have hmin : 1 ≤ (min (c u₀) (d₀ u₀.1 v.1) : ℕ) := by
            rw [min_def]; split_ifs <;> assumption
          have hv1 : 1 ≤ (c v : ℕ) := hmin.trans h2
          exact fun h ↦ by simp [h] at hv1
        · intro hv0
          have hu1 : 1 ≤ (c u₀ : ℕ) := Nat.pos_of_ne_zero fun h ↦ hu₀ (Fin.ext h)
          have hv1 : 1 ≤ (c v : ℕ) := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
          have h1 := (hultra_c u₀ v).1
          have hmin : 1 ≤ (min (c u₀) (c v) : ℕ) := by
            rw [min_def]; split_ifs <;> assumption
          exact Finset.mem_filter.mpr ⟨v.2, hmin.trans h1⟩
      let c' : B → Fin (k + 1) := fun v ↦
        ⟨(c ⟨v.1, mem_level0Blocks_subset hB v.2⟩ : ℕ) - 1, by
          have := (c ⟨v.1, mem_level0Blocks_subset hB v.2⟩).isLt; omega⟩
      have hceq : c = liftExt S B c' := by
        funext v
        dsimp only [liftExt]
        by_cases hvB : v.1 ∈ B
        · have hv0 : c v ≠ 0 := (hB_iff v).mp hvB
          simp only [hvB, ↓reduceDIte]
          apply Fin.ext
          simp only [Fin.val_succ]
          dsimp only [c']
          have hv_eq : (⟨v.1, mem_level0Blocks_subset hB hvB⟩ : S) = v := Subtype.ext rfl
          rw [hv_eq]
          have hv1 : 1 ≤ (c v : ℕ) := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
          omega
        · have hv0 : ¬ c v ≠ 0 := fun h ↦ hvB ((hB_iff v).mpr h)
          push Not at hv0
          simp only [hvB, ↓reduceDIte]
          exact hv0
      exact hcU (Finset.mem_biUnion.mpr
        ⟨B, hB, Finset.mem_image.mpr ⟨c', Finset.mem_univ _, hceq.symm⟩⟩)
    · simp [hultra]
  rw [← Finset.sum_subset hU_sub hzero_out]
  have hdisj : (level0Blocks S d₀ : Set (Finset V)).PairwiseDisjoint imgB := by
    intro B₁ hB₁ B₂ hB₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨c₂, _, hc_eq⟩ := Finset.mem_image.mp hc₂
    obtain ⟨u₀, hu₀⟩ := mem_level0Blocks_nonempty hd₀ hB₁
    have hu₀S : u₀ ∈ S := mem_level0Blocks_subset hB₁ hu₀
    have hval := congrArg (fun f ↦ f ⟨u₀, hu₀S⟩) hc_eq
    by_cases hu₀₂ : u₀ ∈ B₂
    · exact Finset.disjoint_left.mp
        (level0Blocks_pairwiseDisjoint hd₀ hB₁ hB₂ hne) hu₀ hu₀₂
    · simp only [liftExt, hu₀, hu₀₂, ↓reduceDIte] at hval
      exact Fin.succ_ne_zero _ hval.symm
  have hB_sum : ∀ B ∈ level0Blocks S d₀, ∑ i ∈ imgB B, F i =
      ∑ c' : B → Fin (k + 1),
        if IsUltrametricOn (insert v₀ B) (crpExtDepth (depthDrop d₀) v₀ B c') ∧
            P (liftExt S B c') then
          crpInsertCoeff (k + 1) m S v₀ (crpExtDepth d₀ v₀ S (liftExt S B c'))
        else 0 := by
    intro B hB
    have hinj : Function.Injective (liftExt (k := k) S B) := by
      intro c₁ c₂ heq
      funext u
      have huS : u.1 ∈ S := mem_level0Blocks_subset hB u.2
      have hval := congrArg (fun f ↦ f ⟨u.1, huS⟩) heq
      simp only [liftExt, u.2, ↓reduceDIte] at hval
      exact Fin.succ_inj.mp hval
    change ∑ i ∈ Finset.univ.image (liftExt S B), F i = _
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    dsimp only [F]
    simp only [isUltrametricOn_liftExt_iff hv₀ hd₀ hB c']
  rw [Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl hB_sum

private lemma crpInsertCoeff_liftExt_zero {V : Type*} [DecidableEq V]
    (m : Fin 1 → ℝ) {S B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ S)
    {d₀ : V → V → Fin 2} (hd₀ : IsUltrametricOn S d₀)
    (hB : B ∈ level0Blocks S d₀) (c' : B → Fin 1) :
    crpInsertCoeff 1 m S v₀ (crpExtDepth d₀ v₀ S (liftExt S B c')) =
      (B.card : ℝ) - m 0 := by
  let d := crpExtDepth d₀ v₀ S (liftExt S B c')
  have hBsub : B ⊆ S := mem_level0Blocks_subset hB
  have hT₀ : (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) = B := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨huS, h1⟩
      dsimp only [d] at h1
      rw [crpExtDepth_mem_v₀ d₀ hv₀ (liftExt S B c') huS] at h1
      by_cases huB : u ∈ B
      · exact huB
      · simp [liftExt, huB] at h1
    · intro huB
      refine ⟨hBsub huB, ?_⟩
      dsimp only [d]
      rw [crpExtDepth_mem_v₀ d₀ hv₀ (liftExt S B c') (hBsub huB)]
      simp [liftExt, huB]
  have hall : ∀ u ∈ B, depthDrop d u v₀ = 0 := fun u _ ↦ Fin.eq_zero _
  have hBne : B ≠ ∅ := (mem_level0Blocks_nonempty hd₀ hB).ne_empty
  rw [crpInsertCoeff_succ_eq]
  dsimp only
  change (if (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) = ∅ then _
    else if ∀ u ∈ (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)), depthDrop d u v₀ = 0 then
      (topBlockCount 0 (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) (depthDrop d) : ℝ) *
        topWeight 0 (fun r ↦ m r.succ) - m 0
    else _) = _
  rw [hT₀, ite_false_of hBne, ite_true_of hall, topBlockCount_zero, topWeight_zero, mul_one]

private lemma crpInsertCoeff_liftExt_succ {V : Type*} [DecidableEq V] {k' : ℕ}
    (m : Fin (k' + 2) → ℝ) {S B : Finset V} {v₀ : V} (hv₀ : v₀ ∉ S)
    {d₀ : V → V → Fin (k' + 3)} (hd₀ : IsUltrametricOn S d₀)
    (hB : B ∈ level0Blocks S d₀) (c' : B → Fin (k' + 2)) :
    (c' = 0 → crpInsertCoeff (k' + 2) m S v₀ (crpExtDepth d₀ v₀ S (liftExt S B c')) =
      crpInsertCoeff (k' + 1) (fun r ↦ m r.succ) B v₀
        (crpExtDepth (depthDrop d₀) v₀ B c') - m 0) ∧
    (c' ≠ 0 → crpInsertCoeff (k' + 2) m S v₀ (crpExtDepth d₀ v₀ S (liftExt S B c')) =
      crpInsertCoeff (k' + 1) (fun r ↦ m r.succ) B v₀
        (crpExtDepth (depthDrop d₀) v₀ B c')) := by
  let d := crpExtDepth d₀ v₀ S (liftExt S B c')
  let d' := crpExtDepth (depthDrop d₀) v₀ B c'
  have hBsub : B ⊆ S := mem_level0Blocks_subset hB
  have hv₀B : v₀ ∉ B := fun h ↦ hv₀ (hBsub h)
  have hBne : B ≠ ∅ := (mem_level0Blocks_nonempty hd₀ hB).ne_empty
  have hT₀ : (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) = B := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨huS, h1⟩
      dsimp only [d] at h1
      rw [crpExtDepth_mem_v₀ d₀ hv₀ (liftExt S B c') huS] at h1
      by_cases huB : u ∈ B
      · exact huB
      · simp [liftExt, huB] at h1
    · intro huB
      refine ⟨hBsub huB, ?_⟩
      dsimp only [d]
      rw [crpExtDepth_mem_v₀ d₀ hv₀ (liftExt S B c') (hBsub huB)]
      simp [liftExt, huB]
  have hdrop_u_v₀ (u : V) (huB : u ∈ B) : depthDrop d u v₀ = c' ⟨u, huB⟩ := by
    apply Fin.ext
    dsimp only [d]
    simp only [depthDrop_val, crpExtDepth_mem_v₀ d₀ hv₀ (liftExt S B c') (hBsub huB),
      liftExt, huB, ↓reduceDIte, Fin.val_succ]
    omega
  have hdrop_BB (u v : V) (huB : u ∈ B) (hvB : v ∈ B) :
      depthDrop d u v = depthDrop d₀ u v := by
    apply Fin.ext
    dsimp only [d]
    simp only [depthDrop_val, crpExtDepth_mem_mem d₀ v₀ S (liftExt S B c')
      (hBsub huB) (hBsub hvB)]
  have hall_iff : (∀ u ∈ B, depthDrop d u v₀ = 0) ↔ c' = 0 := by
    constructor
    · intro h
      ext u
      have hz := h u.1 u.2
      rw [hdrop_u_v₀ u.1 u.2] at hz
      simp [hz]
    · intro h u huB
      rw [hdrop_u_v₀ u huB, h]
      rfl
  have hbl_eq : level0Blocks B (depthDrop d) = level0Blocks B d' :=
    level0Blocks_congr B fun u huB v hvB ↦ by
      dsimp only [d']
      rw [hdrop_BB u v huB hvB, crpExtDepth_mem_mem (depthDrop d₀) v₀ B c' huB hvB]
  constructor
  · intro hc'0
    have hall : ∀ u ∈ B, depthDrop d u v₀ = 0 := hall_iff.mpr hc'0
    have hT₀' : (B.filter fun u ↦ 1 ≤ (d' u v₀ : ℕ)) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro huB h1
      dsimp only [d'] at h1
      rw [crpExtDepth_mem_v₀ (depthDrop d₀) hv₀B c' huB, hc'0] at h1
      simp at h1
    rw [crpInsertCoeff_succ_eq, crpInsertCoeff_succ_eq]
    dsimp only
    change (if (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) = ∅ then _
      else if ∀ u ∈ (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)), depthDrop d u v₀ = 0 then
        (topBlockCount (k' + 1) (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) (depthDrop d) : ℝ) *
          topWeight (k' + 1) (fun r ↦ m r.succ) - m 0
      else _) = (if (B.filter fun u ↦ 1 ≤ (d' u v₀ : ℕ)) = ∅ then
        ((level0Blocks B d').card : ℝ) * m (Fin.succ 0) else _) - m 0
    rw [hT₀, hT₀', ite_false_of hBne, ite_true_of hall, ite_true_of rfl,
      topBlockCount_succ, hbl_eq, topWeight_succ]
  · intro hc'ne
    have hnotall : ¬ ∀ u ∈ B, depthDrop d u v₀ = 0 := fun h ↦ hc'ne (hall_iff.mp h)
    have hdrop_eq : ∀ u ∈ insert v₀ B, ∀ v ∈ insert v₀ B, depthDrop d u v = d' u v := by
      intro u hu v hv
      rcases Finset.mem_insert.mp hu with rfl | huB <;>
        rcases Finset.mem_insert.mp hv with rfl | hvB
      · apply Fin.ext
        dsimp only [d, d']
        simp [hv₀, hv₀B]
      · apply Fin.ext
        dsimp only [d, d']
        simp [hv₀, hv₀B, crpExtDepth_v₀_mem d₀ hv₀ (liftExt S B c') (hBsub hvB),
          liftExt, hvB]
      · rw [hdrop_u_v₀ u huB]
        dsimp only [d']
        simp [crpExtDepth_mem_v₀ (depthDrop d₀) hv₀B c' huB]
      · rw [hdrop_BB u v huB hvB]
        dsimp only [d']
        simp [crpExtDepth_mem_mem (depthDrop d₀) v₀ B c' huB hvB]
    have hcoeff_eq : ∀ k'' : ℕ, ∀ (m'' : Fin (k'' + 1) → ℝ) (T : Finset V),
        T ⊆ insert v₀ B → v₀ ∉ T →
        ∀ (d₁ d₂ : V → V → Fin (k'' + 2)),
          (∀ u ∈ insert v₀ T, ∀ v ∈ insert v₀ T, d₁ u v = d₂ u v) →
          crpInsertCoeff (k'' + 1) m'' T v₀ d₁ =
            crpInsertCoeff (k'' + 1) m'' T v₀ d₂ := by
      intro k''
      induction k'' with
      | zero =>
        intro m'' T _ hvT d₁ d₂ hd₁₂
        have heq_f : (T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ)) =
            (T.filter fun u ↦ 1 ≤ (d₂ u v₀ : ℕ)) := by
          refine Finset.filter_congr fun u huT ↦ ?_
          rw [hd₁₂ u (Finset.mem_insert_of_mem huT) v₀ (Finset.mem_insert_self v₀ T)]
        have heq_bl : level0Blocks T d₁ = level0Blocks T d₂ :=
          level0Blocks_congr T fun u huT v hvT' ↦
            hd₁₂ u (Finset.mem_insert_of_mem huT) v (Finset.mem_insert_of_mem hvT')
        have heq_all :
            (∀ u ∈ T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ), depthDrop d₁ u v₀ = 0) ↔
            (∀ u ∈ T.filter fun u ↦ 1 ≤ (d₂ u v₀ : ℕ),
              depthDrop d₂ u v₀ = 0) := by
          rw [heq_f]
          refine forall₂_congr fun u huT ↦ ?_
          have huT' := (Finset.mem_filter.mp huT).1
          rw [show depthDrop d₁ u v₀ = depthDrop d₂ u v₀ by
            apply Fin.ext
            simp only [depthDrop_val]
            rw [hd₁₂ u (Finset.mem_insert_of_mem huT') v₀
              (Finset.mem_insert_self v₀ T)]]
        rw [crpInsertCoeff_succ_eq, crpInsertCoeff_succ_eq]
        dsimp only
        by_cases hE : (T.filter fun u ↦ 1 ≤ (d₂ u v₀ : ℕ)) = ∅
        · have hE1 : (T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ)) = ∅ := heq_f.symm ▸ hE
          rw [ite_true_of hE1, ite_true_of hE, heq_bl]
        · have hE1 : (T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ)) ≠ ∅ :=
            fun h ↦ hE (heq_f.symm.trans h)
          rw [ite_false_of hE1, ite_false_of hE]
          by_cases hA :
              ∀ u ∈ (T.filter fun u ↦ 1 ≤ (d₂ u v₀ : ℕ)), depthDrop d₂ u v₀ = 0
          · have hA1 : ∀ u ∈ T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ),
                depthDrop d₁ u v₀ = 0 := heq_all.mpr hA
            rw [ite_true_of hA1, ite_true_of hA, topBlockCount_zero, topBlockCount_zero, heq_f]
          · have hA1 : ¬ ∀ u ∈ T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ),
                depthDrop d₁ u v₀ = 0 := fun hc ↦ hA (heq_all.mp hc)
            rw [ite_false_of hA1, ite_false_of hA,
              crpInsertCoeff_zero, crpInsertCoeff_zero, heq_f]
      | succ k''' ih =>
        intro m'' T hTB hvT d₁ d₂ hd₁₂
        have heq_f : (T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ)) =
            (T.filter fun u ↦ 1 ≤ (d₂ u v₀ : ℕ)) := by
          refine Finset.filter_congr fun u huT ↦ ?_
          rw [hd₁₂ u (Finset.mem_insert_of_mem huT) v₀ (Finset.mem_insert_self v₀ T)]
        have heq_bl : level0Blocks T d₁ = level0Blocks T d₂ :=
          level0Blocks_congr T fun u huT v hvT' ↦
            hd₁₂ u (Finset.mem_insert_of_mem huT) v (Finset.mem_insert_of_mem hvT')
        have heq_all :
            (∀ u ∈ T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ), depthDrop d₁ u v₀ = 0) ↔
            (∀ u ∈ T.filter fun u ↦ 1 ≤ (d₂ u v₀ : ℕ),
              depthDrop d₂ u v₀ = 0) := by
          rw [heq_f]
          refine forall₂_congr fun u huT ↦ ?_
          have huT' := (Finset.mem_filter.mp huT).1
          rw [show depthDrop d₁ u v₀ = depthDrop d₂ u v₀ by
            apply Fin.ext
            simp only [depthDrop_val]
            rw [hd₁₂ u (Finset.mem_insert_of_mem huT') v₀
              (Finset.mem_insert_self v₀ T)]]
        have htop_eq :
            topBlockCount (k''' + 1) (T.filter fun u ↦ 1 ≤ (d₂ u v₀ : ℕ))
              (depthDrop d₁) =
            topBlockCount (k''' + 1) (T.filter fun u ↦ 1 ≤ (d₂ u v₀ : ℕ))
              (depthDrop d₂) := by
          rw [topBlockCount_succ, topBlockCount_succ]
          congr 1
          refine level0Blocks_congr _ fun u hu v hv ↦ ?_
          apply Fin.ext
          simp only [depthDrop_val]
          have huT := (Finset.mem_filter.mp hu).1
          have hvT' := (Finset.mem_filter.mp hv).1
          rw [hd₁₂ u (Finset.mem_insert_of_mem huT) v (Finset.mem_insert_of_mem hvT')]
        rw [crpInsertCoeff_succ_eq, crpInsertCoeff_succ_eq]
        dsimp only
        by_cases hE : (T.filter fun u ↦ 1 ≤ (d₂ u v₀ : ℕ)) = ∅
        · have hE1 : (T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ)) = ∅ := heq_f.symm ▸ hE
          rw [ite_true_of hE1, ite_true_of hE, heq_bl]
        · have hE1 : (T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ)) ≠ ∅ :=
            fun h ↦ hE (heq_f.symm.trans h)
          rw [ite_false_of hE1, ite_false_of hE]
          by_cases hA :
              ∀ u ∈ (T.filter fun u ↦ 1 ≤ (d₂ u v₀ : ℕ)), depthDrop d₂ u v₀ = 0
          · have hA1 : ∀ u ∈ T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ),
                depthDrop d₁ u v₀ = 0 := heq_all.mpr hA
            rw [ite_true_of hA1, ite_true_of hA, heq_f, htop_eq]
          · have hA1 : ¬ ∀ u ∈ T.filter fun u ↦ 1 ≤ (d₁ u v₀ : ℕ),
                depthDrop d₁ u v₀ = 0 := fun hc ↦ hA (heq_all.mp hc)
            rw [ite_false_of hA1, ite_false_of hA, heq_f]
            refine ih (fun r ↦ m'' r.succ) (T.filter fun u ↦ 1 ≤ (d₂ u v₀ : ℕ))
              (Finset.Subset.trans (Finset.filter_subset _ _) hTB)
              (fun h ↦ hvT (Finset.mem_filter.mp h).1) (depthDrop d₁) (depthDrop d₂) ?_
            intro u hu v hv
            apply Fin.ext
            simp only [depthDrop_val]
            have hu' : u ∈ insert v₀ T := by
              rcases Finset.mem_insert.mp hu with hu_eq | hu'
              · rw [hu_eq]; exact Finset.mem_insert_self v₀ T
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hu').1
            have hv' : v ∈ insert v₀ T := by
              rcases Finset.mem_insert.mp hv with hv_eq | hv'
              · rw [hv_eq]; exact Finset.mem_insert_self v₀ T
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hv').1
            rw [hd₁₂ u hu' v hv']
    rw [crpInsertCoeff_succ_eq]
    dsimp only
    change (if (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) = ∅ then _
      else if ∀ u ∈ (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)), depthDrop d u v₀ = 0 then _
      else crpInsertCoeff (k' + 1) (fun r ↦ m r.succ)
        (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) v₀ (depthDrop d)) = _
    rw [hT₀, ite_false_of hBne, ite_false_of hnotall]
    exact hcoeff_eq k' (fun r ↦ m r.succ) B (Finset.subset_insert v₀ B) hv₀B
      (depthDrop d) d' hdrop_eq

lemma crpExtSum_eq_card {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} (m : Fin k → ℝ) {S : Finset V} {v₀ : V}
      (_hv₀ : v₀ ∉ S) (_hS : S.Nonempty)
      {d₀ : V → V → Fin (k + 1)} (_hd₀ : IsUltrametricOn S d₀),
      crpExtSum k m S v₀ d₀ = (S.card : ℝ)
  | 0, m, S, v₀, hv₀, _, d₀, hd₀ => by
    have hc0 : IsUltrametricOn (insert v₀ S) (crpExtDepth d₀ v₀ S (fun _ ↦ 0)) := by
      rw [isUltrametricOn_crpExtDepth_iff hv₀ hd₀]
      intro u v; simp [Fin.eq_zero]
    rw [crpExtSum, Finset.sum_eq_single (fun _ ↦ 0)
      (fun f _ hf ↦ False.elim (hf (funext fun _ ↦ Fin.eq_zero _)))
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
      ite_true_of hc0, crpInsertCoeff_zero]
  | k + 1, m, S, v₀, hv₀, hS, d₀, hd₀ => by
    have hsum : crpExtSum (k + 1) m S v₀ d₀ =
        crpExtMaskSum (k + 1) m S v₀ d₀ (fun _ ↦ True) := by
      dsimp only [crpExtSum, crpExtMaskSum]
      refine Finset.sum_congr rfl fun c _ ↦ by simp
    rw [hsum, crpExtMaskSum_succ_decomp m hv₀ hd₀ (fun _ ↦ True)]
    simp only [↓reduceIte, and_true]
    have hinner (B : Finset V) (hB : B ∈ level0Blocks S d₀) :
        (∑ c' : B → Fin (k + 1),
          if IsUltrametricOn (insert v₀ B) (crpExtDepth (depthDrop d₀) v₀ B c') then
            crpInsertCoeff (k + 1) m S v₀ (crpExtDepth d₀ v₀ S (liftExt S B c'))
          else 0) = (B.card : ℝ) - m 0 := by
      have hBsub : B ⊆ S := mem_level0Blocks_subset hB
      have hv₀B : v₀ ∉ B := fun h ↦ hv₀ (hBsub h)
      have hBne : B.Nonempty := mem_level0Blocks_nonempty hd₀ hB
      have hdB : IsUltrametricOn B (depthDrop d₀) := isUltrametricOn_depthDrop hd₀ hB
      cases k with
      | zero =>
        have hc0 : IsUltrametricOn (insert v₀ B)
            (crpExtDepth (depthDrop d₀) v₀ B (fun _ ↦ 0)) := by
          rw [isUltrametricOn_crpExtDepth_iff hv₀B hdB]
          intro u v; simp [Fin.eq_zero]
        rw [Finset.sum_eq_single (fun _ ↦ 0)
          (fun f _ hf ↦ False.elim (hf (funext fun _ ↦ Fin.eq_zero _)))
          (fun h ↦ False.elim (h (Finset.mem_univ _))),
          ite_true_of hc0]
        exact crpInsertCoeff_liftExt_zero m hv₀ hd₀ hB (fun _ ↦ 0)
      | succ k' =>
        have hc0 : IsUltrametricOn (insert v₀ B)
            (crpExtDepth (depthDrop d₀) v₀ B (0 : B → Fin (k' + 2))) := by
          rw [isUltrametricOn_crpExtDepth_iff hv₀B hdB]
          intro u v; simp
        have hcongr (c' : B → Fin (k' + 2)) :
            (if IsUltrametricOn (insert v₀ B) (crpExtDepth (depthDrop d₀) v₀ B c') then
              crpInsertCoeff (k' + 2) m S v₀ (crpExtDepth d₀ v₀ S (liftExt S B c'))
            else 0) =
            (if IsUltrametricOn (insert v₀ B) (crpExtDepth (depthDrop d₀) v₀ B c') then
              crpInsertCoeff (k' + 1) (fun r ↦ m r.succ) B v₀
                (crpExtDepth (depthDrop d₀) v₀ B c')
            else 0) - (if c' = 0 then m 0 else 0) := by
          by_cases hultra :
              IsUltrametricOn (insert v₀ B) (crpExtDepth (depthDrop d₀) v₀ B c')
          · rw [ite_true_of hultra, ite_true_of hultra]
            by_cases hc : c' = 0
            · rw [ite_true_of hc]
              exact (crpInsertCoeff_liftExt_succ m hv₀ hd₀ hB c').1 hc
            · rw [ite_false_of hc, sub_zero]
              exact (crpInsertCoeff_liftExt_succ m hv₀ hd₀ hB c').2 hc
          · have hc : c' ≠ 0 := fun heq ↦ hultra (heq ▸ hc0)
            rw [ite_false_of hultra, ite_false_of hultra, ite_false_of hc, sub_zero]
        simp_rw [hcongr, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hih := crpExtSum_eq_card (fun r : Fin (k' + 1) ↦ m r.succ) hv₀B hBne hdB
        dsimp only [crpExtSum] at hih
        rw [hih]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Nat.cast_sum, sum_card_level0Blocks hd₀]
    ring

lemma crpExtTailSum_eq {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} (m : Fin k → ℝ) {S : Finset V} {v₀ : V} (_hv₀ : v₀ ∉ S)
      {d₀ : V → V → Fin (k + 1)} (_hd₀ : IsUltrametricOn S d₀) (u₀ : S) {r : ℕ}
      (hr1 : 1 ≤ r) (hrk : r ≤ k),
      crpExtTailSum k m S v₀ d₀ u₀ r =
        1 - m ⟨r - 1, by omega⟩ +
          ((S.erase u₀.1).filter fun w ↦ r ≤ (d₀ u₀.1 w : ℕ)).card
  | 0, _, _, _, _, _, _, _, r, hr1, hr0 => by omega
  | k + 1, m, S, v₀, hv₀, d₀, hd₀, u₀, r, hr1, hrk => by
    have hsum : crpExtTailSum (k + 1) m S v₀ d₀ u₀ r =
        crpExtMaskSum (k + 1) m S v₀ d₀ (fun c ↦ r ≤ (c u₀ : ℕ)) := rfl
    rw [hsum, crpExtMaskSum_succ_decomp m hv₀ hd₀ (fun c ↦ r ≤ (c u₀ : ℕ))]
    have hc0_cond : ¬ r ≤ ((fun _ : S ↦ (0 : Fin (k + 2))) u₀ : ℕ) := by simp; omega
    simp only [hc0_cond, ↓reduceIte, zero_add]
    let B₀ := level0Class S d₀ u₀.1
    have hB₀ : B₀ ∈ level0Blocks S d₀ := Finset.mem_image_of_mem _ u₀.2
    have hu₀B₀ : u₀.1 ∈ B₀ := mem_level0Class_self hd₀ u₀.2
    have hout : ∀ B ∈ level0Blocks S d₀, B ≠ B₀ →
        (∑ c' : B → Fin (k + 1),
          if IsUltrametricOn (insert v₀ B) (crpExtDepth (depthDrop d₀) v₀ B c') ∧
              r ≤ (liftExt S B c' u₀ : ℕ) then
            crpInsertCoeff (k + 1) m S v₀ (crpExtDepth d₀ v₀ S (liftExt S B c'))
          else 0) = 0 := by
      intro B hB hne
      refine Finset.sum_eq_zero fun c' _ ↦ ?_
      have hu₀_not : u₀.1 ∉ B := fun h ↦
        Finset.disjoint_left.mp (level0Blocks_pairwiseDisjoint hd₀ hB hB₀ hne) h hu₀B₀
      have hcond : ¬ r ≤ (liftExt S B c' u₀ : ℕ) := by
        simp [liftExt, hu₀_not]; omega
      simp [hcond]
    rw [← Finset.add_sum_erase (level0Blocks S d₀) _ hB₀,
      Finset.sum_eq_zero fun B hB ↦
        hout B (Finset.mem_erase.mp hB).2 (Finset.mem_erase.mp hB).1,
      add_zero]
    have hB₀_sub : B₀ ⊆ S := mem_level0Blocks_subset hB₀
    have hv₀B₀ : v₀ ∉ B₀ := fun h ↦ hv₀ (hB₀_sub h)
    have hB₀_ne : B₀.Nonempty := ⟨u₀.1, hu₀B₀⟩
    have hdB₀ : IsUltrametricOn B₀ (depthDrop d₀) := isUltrametricOn_depthDrop hd₀ hB₀
    by_cases hr_one : r = 1
    · subst hr_one
      have hcond_true (c' : B₀ → Fin (k + 1)) : 1 ≤ (liftExt S B₀ c' u₀ : ℕ) := by
        simp [liftExt, hu₀B₀]
      simp only [hcond_true, and_true, Nat.sub_self, Fin.zero_eta]
      have hcard_eq :
          ((S.erase u₀.1).filter fun w ↦ 1 ≤ (d₀ u₀.1 w : ℕ)) = B₀.erase u₀.1 := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase, B₀, level0Class_def]
        tauto
      have hsum_B₀ : (∑ c' : B₀ → Fin (k + 1),
          if IsUltrametricOn (insert v₀ B₀) (crpExtDepth (depthDrop d₀) v₀ B₀ c') then
            crpInsertCoeff (k + 1) m S v₀ (crpExtDepth d₀ v₀ S (liftExt S B₀ c'))
          else 0) = (B₀.card : ℝ) - m 0 := by
        cases k with
        | zero =>
          have hc0 : IsUltrametricOn (insert v₀ B₀)
              (crpExtDepth (depthDrop d₀) v₀ B₀ (fun _ ↦ 0)) := by
            rw [isUltrametricOn_crpExtDepth_iff hv₀B₀ hdB₀]
            intro u v; simp [Fin.eq_zero]
          rw [Finset.sum_eq_single (fun _ ↦ 0)
            (fun f _ hf ↦ False.elim (hf (funext fun _ ↦ Fin.eq_zero _)))
            (fun h ↦ False.elim (h (Finset.mem_univ _))),
            ite_true_of hc0]
          exact crpInsertCoeff_liftExt_zero m hv₀ hd₀ hB₀ (fun _ ↦ 0)
        | succ k' =>
          have hc0 : IsUltrametricOn (insert v₀ B₀)
              (crpExtDepth (depthDrop d₀) v₀ B₀ (0 : B₀ → Fin (k' + 2))) := by
            rw [isUltrametricOn_crpExtDepth_iff hv₀B₀ hdB₀]
            intro u v; simp
          have hcongr (c' : B₀ → Fin (k' + 2)) :
              (if IsUltrametricOn (insert v₀ B₀)
                  (crpExtDepth (depthDrop d₀) v₀ B₀ c') then
                crpInsertCoeff (k' + 2) m S v₀ (crpExtDepth d₀ v₀ S (liftExt S B₀ c'))
              else 0) =
              (if IsUltrametricOn (insert v₀ B₀)
                  (crpExtDepth (depthDrop d₀) v₀ B₀ c') then
                crpInsertCoeff (k' + 1) (fun s ↦ m s.succ) B₀ v₀
                  (crpExtDepth (depthDrop d₀) v₀ B₀ c')
              else 0) - (if c' = 0 then m 0 else 0) := by
            by_cases hultra :
                IsUltrametricOn (insert v₀ B₀) (crpExtDepth (depthDrop d₀) v₀ B₀ c')
            · rw [ite_true_of hultra, ite_true_of hultra]
              by_cases hc : c' = 0
              · rw [ite_true_of hc]
                exact (crpInsertCoeff_liftExt_succ m hv₀ hd₀ hB₀ c').1 hc
              · rw [ite_false_of hc, sub_zero]
                exact (crpInsertCoeff_liftExt_succ m hv₀ hd₀ hB₀ c').2 hc
            · have hc : c' ≠ 0 := fun heq ↦ hultra (heq ▸ hc0)
              rw [ite_false_of hultra, ite_false_of hultra, ite_false_of hc, sub_zero]
          simp_rw [hcongr, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
          have hih := crpExtSum_eq_card (fun s : Fin (k' + 1) ↦ m s.succ)
            hv₀B₀ hB₀_ne hdB₀
          dsimp only [crpExtSum] at hih
          rw [hih]
      rw [hsum_B₀, hcard_eq, Finset.card_erase_of_mem hu₀B₀]
      have hpos : 1 ≤ B₀.card := hB₀_ne.card_pos
      rw [Nat.cast_sub hpos, Nat.cast_one]
      ring
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        cases k with
        | zero => omega
        | succ k' => exact ⟨k', rfl⟩
      have hr2 : 2 ≤ r := by omega
      have hcond_iff (c' : B₀ → Fin (k' + 2)) :
          r ≤ (liftExt S B₀ c' u₀ : ℕ) ↔
            r - 1 ≤ (c' ⟨u₀.1, hu₀B₀⟩ : ℕ) := by
        simp only [liftExt, hu₀B₀, ↓reduceDIte, Fin.val_succ]
        omega
      have hcongr (c' : B₀ → Fin (k' + 2)) :
          (if IsUltrametricOn (insert v₀ B₀) (crpExtDepth (depthDrop d₀) v₀ B₀ c') ∧
              r ≤ (liftExt S B₀ c' u₀ : ℕ) then
            crpInsertCoeff (k' + 2) m S v₀ (crpExtDepth d₀ v₀ S (liftExt S B₀ c'))
          else 0) =
          (if IsUltrametricOn (insert v₀ B₀) (crpExtDepth (depthDrop d₀) v₀ B₀ c') ∧
              r - 1 ≤ (c' ⟨u₀.1, hu₀B₀⟩ : ℕ) then
            crpInsertCoeff (k' + 1) (fun s ↦ m s.succ) B₀ v₀
              (crpExtDepth (depthDrop d₀) v₀ B₀ c')
          else 0) := by
        by_cases hultra :
            IsUltrametricOn (insert v₀ B₀) (crpExtDepth (depthDrop d₀) v₀ B₀ c')
        · by_cases hle : r - 1 ≤ (c' ⟨u₀.1, hu₀B₀⟩ : ℕ)
          · have hle' : r ≤ (liftExt S B₀ c' u₀ : ℕ) := (hcond_iff c').mpr hle
            have hc_ne : c' ≠ 0 := by
              intro hc0
              rw [hc0] at hle
              simp at hle
              omega
            rw [ite_true_of ⟨hultra, hle'⟩, ite_true_of ⟨hultra, hle⟩]
            exact (crpInsertCoeff_liftExt_succ m hv₀ hd₀ hB₀ c').2 hc_ne
          · have hle' : ¬ r ≤ (liftExt S B₀ c' u₀ : ℕ) :=
              fun h ↦ hle ((hcond_iff c').mp h)
            rw [ite_false_of (fun h ↦ hle' h.2), ite_false_of (fun h ↦ hle h.2)]
        · rw [ite_false_of (fun h ↦ hultra h.1), ite_false_of (fun h ↦ hultra h.1)]
      simp_rw [hcongr]
      have hih := crpExtTailSum_eq (fun s : Fin (k' + 1) ↦ m s.succ) hv₀B₀ hdB₀
        ⟨u₀.1, hu₀B₀⟩ (r := r - 1) (by omega) (by omega)
      dsimp only [crpExtTailSum] at hih
      rw [hih]
      have hfilt :
          ((B₀.erase u₀.1).filter fun w ↦ r - 1 ≤ (depthDrop d₀ u₀.1 w : ℕ)) =
          ((S.erase u₀.1).filter fun w ↦ r ≤ (d₀ u₀.1 w : ℕ)) := by
        rw [Finset.ext_iff]
        intro w
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase, Finset.mem_erase,
          show B₀ = level0Class S d₀ u₀.1 from rfl, level0Class_def, Finset.mem_filter,
          depthDrop_val]
        constructor
        · rintro ⟨⟨hne, hwS, hw1⟩, hwr⟩
          exact ⟨⟨hne, hwS⟩, by omega⟩
        · rintro ⟨⟨hne, hwS⟩, hwr⟩
          exact ⟨⟨hne, hwS, by omega⟩, by omega⟩
      rw [hfilt]
      have hfin : (⟨(r - 1) - 1, by omega⟩ : Fin (k' + 1)).succ = ⟨r - 1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      rw [hfin]

lemma crpProb_pair_lt {k : ℕ} (_hk : 1 ≤ k) {m : Fin k → ℝ}
    (hm : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) (r : Fin k) :
    (∑ d : Fin 2 → Fin 2 → Fin (k + 1),
      if (d 0 1 : ℕ) < (r : ℕ) + 1 then crpProb k m Finset.univ d else 0) = m r := by
  classical
  let S : Finset (Fin 2) := {0}
  let v₀ : Fin 2 := 1
  have hv₀ : v₀ ∉ S := by simp [S, v₀]
  have hS : S.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hins : insert v₀ S = (Finset.univ : Finset (Fin 2)) := by
    ext i; fin_cases i <;> simp [S, v₀]
  let d₀ : Fin 2 → Fin 2 → Fin (k + 1) := fun _ _ ↦ Fin.last k
  have hd₀ : IsUltrametricOn S d₀ :=
    ⟨fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ by dsimp only [d₀]; simp⟩
  let u₀ : S := ⟨0, Finset.mem_singleton_self 0⟩
  have hsum_all := crpProb_sum_univ_eq_one (k := k) (n := 2) hm hm_mono
  have htail : (∑ d : Fin 2 → Fin 2 → Fin (k + 1),
      if (r : ℕ) + 1 ≤ (d 0 1 : ℕ) then crpProb k m Finset.univ d else 0) = 1 - m r := by
    let mapC : (S → Fin (k + 1)) → (Fin 2 → Fin 2 → Fin (k + 1)) :=
      fun c ↦ crpExtDepth d₀ v₀ S c
    have hinj : Function.Injective mapC := by
      intro c₁ c₂ heq
      funext u
      have hu := Finset.mem_singleton.mp u.2
      have h0 : u = u₀ := Subtype.ext hu
      rw [h0]
      have hval := congrArg (fun d ↦ d 0 1) heq
      dsimp only [mapC] at hval
      rw [show (1 : Fin 2) = v₀ from rfl,
        crpExtDepth_mem_v₀ d₀ hv₀ c₁ (Finset.mem_singleton_self 0),
        crpExtDepth_mem_v₀ d₀ hv₀ c₂ (Finset.mem_singleton_self 0)] at hval
      exact hval
    have hzero : ∀ d ∈ (Finset.univ : Finset (Fin 2 → Fin 2 → Fin (k + 1))),
        d ∉ Finset.univ.image mapC →
        (if (r : ℕ) + 1 ≤ (d 0 1 : ℕ) then crpProb k m Finset.univ d else 0) = 0 := by
      intro d _ hd_not
      by_cases hultra : IsUltrametricOn Finset.univ d
      · exfalso
        let c : S → Fin (k + 1) := fun _ ↦ d 0 1
        have heq : mapC c = d := by
          ext i j
          fin_cases i <;> fin_cases j
          · simp [mapC, d₀, S, v₀, hultra.2.1 0 (Finset.mem_univ 0)]
          · simp [mapC, d₀, S, v₀, c]
          · simp [mapC, d₀, S, v₀, c, hultra.1 1 (Finset.mem_univ 1) 0 (Finset.mem_univ 0)]
          · simp [mapC, d₀, S, v₀, hultra.2.1 1 (Finset.mem_univ 1)]
        exact hd_not (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, heq⟩)
      · rw [crpProb_of_not_ultrametric m hultra, ite_self]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mapC)) hzero,
      Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    have hcongr (c : S → Fin (k + 1)) :
        (if (r : ℕ) + 1 ≤ (mapC c 0 1 : ℕ) then crpProb k m Finset.univ (mapC c) else 0) =
        (if IsUltrametricOn (insert v₀ S) (crpExtDepth d₀ v₀ S c) ∧
            (r : ℕ) + 1 ≤ (c u₀ : ℕ) then
          crpInsertCoeff k m S v₀ (crpExtDepth d₀ v₀ S c) else 0) := by
      have hm01 : mapC c 0 1 = c u₀ := by
        simp [mapC, d₀, v₀, u₀,
          crpExtDepth_mem_v₀ d₀ hv₀ _ (Finset.mem_singleton_self 0)]
      rw [hm01]
      by_cases hc : IsUltrametricOn (insert v₀ S) (crpExtDepth d₀ v₀ S c)
      · have hc' : IsUltrametricOn Finset.univ (mapC c) := hins ▸ hc
        have hins_p := crpProb_insert hm hm_mono hv₀ hS hc
        have hcong : crpProb k m S (crpExtDepth d₀ v₀ S c) = crpProb k m S d₀ :=
          crpProb_congr m S fun u hu v hv ↦ crpExtDepth_mem_mem d₀ v₀ S c hu hv
        rw [hins, Finset.card_singleton, Nat.cast_one, div_one, hcong,
          crpProb_singleton m hd₀, mul_one] at hins_p
        by_cases hle : (r : ℕ) + 1 ≤ (c u₀ : ℕ)
        · simp only [hle, hc, and_self, ↓reduceIte]
          exact hins_p
        · simp [hc, hle]
      · have hc' : ¬ IsUltrametricOn Finset.univ (mapC c) := fun h ↦ hc (hins.symm ▸ h)
        simp [hc, crpProb_of_not_ultrametric m hc']
    simp_rw [hcongr]
    have hts := crpExtTailSum_eq m hv₀ hd₀ u₀ (r := (r : ℕ) + 1) (by omega) r.isLt
    dsimp only [crpExtTailSum] at hts
    rw [hts]
    have hfilt : ((S.erase 0).filter fun w ↦ (r : ℕ) + 1 ≤ (d₀ 0 w : ℕ)) = ∅ := by
      simp [S]
    change 1 - m ⟨(r : ℕ) + 1 - 1, _⟩ +
        ((S.erase u₀.1).filter fun w ↦ (r : ℕ) + 1 ≤ (d₀ u₀.1 w : ℕ)).card = 1 - m r
    rw [show u₀.1 = 0 from rfl, hfilt, Finset.card_empty, Nat.cast_zero, add_zero]
    rfl
  have hsplit (d : Fin 2 → Fin 2 → Fin (k + 1)) :
      crpProb k m Finset.univ d =
        (if (d 0 1 : ℕ) < (r : ℕ) + 1 then crpProb k m Finset.univ d else 0) +
        (if (r : ℕ) + 1 ≤ (d 0 1 : ℕ) then crpProb k m Finset.univ d else 0) := by
    by_cases h : (d 0 1 : ℕ) < (r : ℕ) + 1
    · have hnot : ¬ (r : ℕ) + 1 ≤ (d 0 1 : ℕ) := by omega
      simp [h, hnot]
    · have hle : (r : ℕ) + 1 ≤ (d 0 1 : ℕ) := by omega
      simp [h, hle]
  have hsum' : ∑ d : Fin 2 → Fin 2 → Fin (k + 1), crpProb k m Finset.univ d =
      (∑ d : Fin 2 → Fin 2 → Fin (k + 1),
        if (d 0 1 : ℕ) < (r : ℕ) + 1 then crpProb k m Finset.univ d else 0) +
      (∑ d : Fin 2 → Fin 2 → Fin (k + 1),
        if (r : ℕ) + 1 ≤ (d 0 1 : ℕ) then crpProb k m Finset.univ d else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ hsplit d
  linarith

lemma crpProb_insert_tail_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {m : Fin k → ℝ}
    (hm : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m)
    (d₀ : Fin n → Fin n → Fin (k + 1)) (hd₀ : IsUltrametricOn Finset.univ d₀)
    {s : ℕ} (hsk : s ≤ k) :
    (∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
      if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
          s ≤ (d ⟨0, by omega⟩ (Fin.last n) : ℕ) then
        crpProb k m Finset.univ d else 0) =
    (1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
      ((∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
          if s ≤ (d₂ 0 1 : ℕ) then crpProb k m Finset.univ d₂ else 0) +
        ∑ j : Fin n,
          if j = ⟨0, hn⟩ then 0 else
            if s ≤ (d₀ ⟨0, hn⟩ j : ℕ) then (1 : ℝ) else 0) := by
  classical
  let e : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
  let S : Finset (Fin (n + 1)) := Finset.univ.map e
  let v₀ : Fin (n + 1) := Fin.last n
  have hv₀ : v₀ ∉ S := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact Fin.castSucc_ne_last i hi
  have hins : insert v₀ S = (Finset.univ : Finset (Fin (n + 1))) := by
    ext x
    simp only [Finset.mem_insert, S, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) x
  have hS_card : S.card = n := by simp [S]
  have hS_ne : S.Nonempty := ⟨e ⟨0, hn⟩, Finset.mem_map_of_mem e (Finset.mem_univ _)⟩
  let d₀' : Fin (n + 1) → Fin (n + 1) → Fin (k + 1) := fun a b ↦
    if ha : a.1 < n then
      if hb : b.1 < n then d₀ ⟨a.1, ha⟩ ⟨b.1, hb⟩ else Fin.last k
    else Fin.last k
  have hd₀'_cast (i j : Fin n) : d₀' i.castSucc j.castSucc = d₀ i j := by
    simp [d₀', i.isLt, j.isLt]
  have hd₀'_ultra : IsUltrametricOn S d₀' := by
    rw [show S = Finset.univ.map e from rfl, isUltrametricOn_map_emb]
    refine ⟨fun u _ v _ ↦ ?_, fun u _ ↦ ?_, fun u _ w _ v _ ↦ ?_⟩
    · simp only [e, Fin.castSuccEmb_apply, hd₀'_cast]
      exact hd₀.1 u (Finset.mem_univ u) v (Finset.mem_univ v)
    · simp only [e, Fin.castSuccEmb_apply, hd₀'_cast]
      exact hd₀.2.1 u (Finset.mem_univ u)
    · simp only [e, Fin.castSuccEmb_apply, hd₀'_cast]
      exact hd₀.2.2 u (Finset.mem_univ u) w (Finset.mem_univ w) v (Finset.mem_univ v)
  have hp_d₀' : crpProb k m S d₀' = crpProb k m Finset.univ d₀ := by
    rw [show S = Finset.univ.map e from rfl, crpProb_map_emb]
    congr 1; funext i j; exact hd₀'_cast i j
  let mapC : (S → Fin (k + 1)) → (Fin (n + 1) → Fin (n + 1) → Fin (k + 1)) :=
    fun c ↦ crpExtDepth d₀' v₀ S c
  have hinj : Function.Injective mapC := by
    intro c₁ c₂ heq
    funext u
    have hu_mem : u.1 ∈ S := u.2
    have hval := congrArg (fun d ↦ d u.1 v₀) heq
    simpa [mapC, crpExtDepth_mem_v₀ d₀' hv₀ _ hu_mem] using hval
  have hzero_out :
      ∀ d ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (n + 1) → Fin (k + 1))),
      d ∉ Finset.univ.image mapC →
      (if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
          s ≤ (d ⟨0, by omega⟩ (Fin.last n) : ℕ) then crpProb k m Finset.univ d else 0) =
        0 := by
    intro d _ hd_not
    by_cases hcond : (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
        s ≤ (d ⟨0, by omega⟩ (Fin.last n) : ℕ)
    · by_cases hultra : IsUltrametricOn Finset.univ d
      · exfalso
        let c : S → Fin (k + 1) := fun u ↦ d u.1 v₀
        have heq : mapC c = d := by
          funext a b
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · refine Fin.lastCases ?_ (fun b'' ↦ ?_) b
            · dsimp only [mapC]
              rw [crpExtDepth_v₀_v₀ d₀' hv₀ c]
              exact (hultra.2.1 v₀ (Finset.mem_univ v₀)).symm
            · have hbS : (b''.castSucc : Fin (n + 1)) ∈ S :=
                Finset.mem_map.mpr ⟨b'', Finset.mem_univ _, rfl⟩
              dsimp only [mapC]
              rw [crpExtDepth_v₀_mem d₀' hv₀ c hbS]
              exact hultra.1 b''.castSucc (Finset.mem_univ _) v₀ (Finset.mem_univ _)
          · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
            · have haS : (a'.castSucc : Fin (n + 1)) ∈ S :=
                Finset.mem_map.mpr ⟨a', Finset.mem_univ _, rfl⟩
              exact crpExtDepth_mem_v₀ d₀' hv₀ c haS
            · have haS : (a'.castSucc : Fin (n + 1)) ∈ S :=
                Finset.mem_map.mpr ⟨a', Finset.mem_univ _, rfl⟩
              have hbS : (b'.castSucc : Fin (n + 1)) ∈ S :=
                Finset.mem_map.mpr ⟨b', Finset.mem_univ _, rfl⟩
              dsimp only [mapC]
              rw [crpExtDepth_mem_mem d₀' v₀ S c haS hbS, hd₀'_cast a' b',
                (hcond.1 a' b').symm]
        exact hd_not (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, heq⟩)
      · rw [crpProb_of_not_ultrametric m hultra, ite_self]
    · rw [ite_false_of hcond]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mapC)) hzero_out,
    Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  let u₀ : S := ⟨(⟨0, hn⟩ : Fin n).castSucc,
    Finset.mem_map.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  have hu₀_cast : u₀.1 = (⟨0, by omega⟩ : Fin (n + 1)) := rfl
  have hcongr (c : S → Fin (k + 1)) :
      (if (∀ i j : Fin n, mapC c i.castSucc j.castSucc = d₀ i j) ∧
          s ≤ (mapC c ⟨0, by omega⟩ (Fin.last n) : ℕ) then
        crpProb k m Finset.univ (mapC c) else 0) =
      (crpProb k m Finset.univ d₀ / (n : ℝ)) *
        (if IsUltrametricOn (insert v₀ S) (crpExtDepth d₀' v₀ S c) ∧
            s ≤ (c u₀ : ℕ) then
          crpInsertCoeff k m S v₀ (crpExtDepth d₀' v₀ S c) else 0) := by
    have hcast (i j : Fin n) : mapC c i.castSucc j.castSucc = d₀ i j := by
      have hiS : (i.castSucc : Fin (n + 1)) ∈ S :=
        Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hjS : (j.castSucc : Fin (n + 1)) ∈ S :=
        Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
      rw [show mapC c i.castSucc j.castSucc = d₀' i.castSucc j.castSucc from
        crpExtDepth_mem_mem d₀' v₀ S c hiS hjS, hd₀'_cast i j]
    have h0n : mapC c ⟨0, by omega⟩ (Fin.last n) = c u₀ := by
      rw [← hu₀_cast]
      exact crpExtDepth_mem_v₀ d₀' hv₀ c u₀.2
    rw [h0n]
    by_cases hc : IsUltrametricOn (insert v₀ S) (crpExtDepth d₀' v₀ S c)
    · have hc' : IsUltrametricOn Finset.univ (mapC c) := hins ▸ hc
      have hins_p := crpProb_insert hm hm_mono hv₀ hS_ne hc
      have hcong : crpProb k m S (crpExtDepth d₀' v₀ S c) = crpProb k m S d₀' :=
        crpProb_congr m S fun u hu v hv ↦ crpExtDepth_mem_mem d₀' v₀ S c hu hv
      rw [hins, hS_card, hcong, hp_d₀'] at hins_p
      by_cases hle : s ≤ (c u₀ : ℕ)
      · rw [ite_true_of ⟨hcast, hle⟩, ite_true_of ⟨hc, hle⟩]
        dsimp only [mapC]
        rw [hins_p]
        ring
      · simp [hc, hle]
    · have hc' : ¬ IsUltrametricOn Finset.univ (mapC c) := fun h ↦ hc (hins.symm ▸ h)
      simp [hc, crpProb_of_not_ultrametric m hc']
  simp_rw [hcongr, ← Finset.mul_sum]
  have hcard_j : (((S.erase u₀.1).filter fun w ↦ s ≤ (d₀' u₀.1 w : ℕ)).card : ℝ) =
      ∑ j : Fin n,
        if j = ⟨0, hn⟩ then 0 else
          if s ≤ (d₀ ⟨0, hn⟩ j : ℕ) then (1 : ℝ) else 0 := by
    have heq : (S.erase u₀.1).filter (fun w ↦ s ≤ (d₀' u₀.1 w : ℕ)) =
        ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).filter
          fun j ↦ s ≤ (d₀ ⟨0, hn⟩ j : ℕ)).map e := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_map, Finset.mem_univ,
        true_and, S]
      constructor
      · rintro ⟨⟨hne, j, _, rfl⟩, hle⟩
        refine ⟨j, ⟨⟨fun hj0 ↦ hne (by simp [u₀, e, hj0]), trivial⟩, ?_⟩, rfl⟩
        change s ≤ (d₀' (⟨0, hn⟩ : Fin n).castSucc j.castSucc : ℕ) at hle
        rwa [hd₀'_cast ⟨0, hn⟩ j] at hle
      · rintro ⟨j, ⟨⟨hj0, _⟩, hle⟩, rfl⟩
        refine ⟨⟨fun heq ↦ hj0 (Fin.castSucc_inj.mp (by simpa [u₀, e] using heq)),
          ⟨j, rfl⟩⟩, ?_⟩
        change s ≤ (d₀' (⟨0, hn⟩ : Fin n).castSucc j.castSucc : ℕ)
        rwa [hd₀'_cast ⟨0, hn⟩ j]
    rw [heq, Finset.card_map, Finset.card_filter, Nat.cast_sum]
    conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hj).1
    rw [ite_false_of hj0]
    split_ifs <;> simp
  by_cases hs0 : s = 0
  · subst hs0
    have hsum1 := crpExtSum_eq_card m hv₀ hS_ne hd₀'_ultra
    dsimp only [crpExtSum] at hsum1
    have hlhs_eq : (∑ c : S → Fin (k + 1),
        if IsUltrametricOn (insert v₀ S) (crpExtDepth d₀' v₀ S c) ∧
            0 ≤ (c u₀ : ℕ) then
          crpInsertCoeff k m S v₀ (crpExtDepth d₀' v₀ S c) else 0) =
        ∑ c : S → Fin (k + 1),
          if IsUltrametricOn (insert v₀ S) (crpExtDepth d₀' v₀ S c) then
            crpInsertCoeff k m S v₀ (crpExtDepth d₀' v₀ S c) else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ by simp
    have hpair1 : (∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
        if 0 ≤ (d₂ 0 1 : ℕ) then crpProb k m Finset.univ d₂ else 0) = 1 := by
      simpa using crpProb_sum_univ_eq_one (k := k) (n := 2) hm hm_mono
    have hrhs_j : (∑ j : Fin n,
          if j = ⟨0, hn⟩ then 0 else
            if 0 ≤ (d₀ ⟨0, hn⟩ j : ℕ) then (1 : ℝ) else 0) =
        (n : ℝ) - 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      simp only [↓reduceIte, zero_add]
      have hcongr' : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩,
          (if j = ⟨0, hn⟩ then (0 : ℝ) else
            if 0 ≤ (d₀ ⟨0, hn⟩ j : ℕ) then 1 else 0) = 1 := by
        intro j hj; simp [(Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl hcongr', Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
    rw [hlhs_eq, hsum1, hS_card, hpair1, hrhs_j]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
    ring
  · have hs1 : 1 ≤ s := by omega
    have hts := crpExtTailSum_eq m hv₀ hd₀'_ultra u₀ hs1 hsk
    dsimp only [crpExtTailSum] at hts
    rw [hts, hcard_j]
    let r' : Fin k := ⟨s - 1, by omega⟩
    have hpair_ge : (∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
        if s ≤ (d₂ 0 1 : ℕ) then crpProb k m Finset.univ d₂ else 0) = 1 - m r' := by
      have hlt := crpProb_pair_lt hk hm hm_mono r'
      have hsum_all := crpProb_sum_univ_eq_one (k := k) (n := 2) hm hm_mono
      have hr'eq : (r' : ℕ) + 1 = s := by simp [r']; omega
      rw [hr'eq] at hlt
      have hsplit (d₂ : Fin 2 → Fin 2 → Fin (k + 1)) :
          crpProb k m Finset.univ d₂ =
            (if (d₂ 0 1 : ℕ) < s then crpProb k m Finset.univ d₂ else 0) +
            (if s ≤ (d₂ 0 1 : ℕ) then crpProb k m Finset.univ d₂ else 0) := by
        by_cases h : (d₂ 0 1 : ℕ) < s
        · have hnot : ¬ s ≤ (d₂ 0 1 : ℕ) := by omega
          simp [h, hnot]
        · have hle : s ≤ (d₂ 0 1 : ℕ) := by omega
          simp [h, hle]
      have hsum' : ∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1), crpProb k m Finset.univ d₂ =
          (∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
            if (d₂ 0 1 : ℕ) < s then crpProb k m Finset.univ d₂ else 0) +
          (∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
            if s ≤ (d₂ 0 1 : ℕ) then crpProb k m Finset.univ d₂ else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d₂ _ ↦ hsplit d₂
      linarith
    rw [hpair_ge]
    ring

lemma crpProb_insert_eq_at {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {m : Fin k → ℝ}
    (hm : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m)
    (d₀ : Fin n → Fin n → Fin (k + 1)) (hd₀ : IsUltrametricOn Finset.univ d₀)
    (s : Fin (k + 1)) :
    (∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
      if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
          d ⟨0, by omega⟩ (Fin.last n) = s then
        crpProb k m Finset.univ d else 0) =
    (1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
      ((∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
          if d₂ 0 1 = s then crpProb k m Finset.univ d₂ else 0) +
        ∑ j : Fin n,
          if j = ⟨0, hn⟩ then 0 else if d₀ ⟨0, hn⟩ j = s then (1 : ℝ) else 0) := by
  by_cases hlast : (s : ℕ) = k
  · have htail := crpProb_insert_tail_eq hk hn hm hm_mono d₀ hd₀ (s := k) le_rfl
    have heq_s : ∀ a : Fin (k + 1), (a = s ↔ k ≤ (a : ℕ)) := fun a ↦ by
      have := a.isLt
      constructor
      · intro h; rw [h, hlast]
      · intro h; apply Fin.ext; omega
    simp_rw [heq_s]
    exact htail
  · have hs_succ : (s : ℕ) + 1 ≤ k := by have := s.isLt; omega
    have h1 := crpProb_insert_tail_eq hk hn hm hm_mono d₀ hd₀ (s := (s : ℕ)) (by omega)
    have h2 := crpProb_insert_tail_eq hk hn hm hm_mono d₀ hd₀ (s := (s : ℕ) + 1) hs_succ
    have hdiff_LHS :
        (∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
          if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
              d ⟨0, by omega⟩ (Fin.last n) = s then
            crpProb k m Finset.univ d else 0) =
        (∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
          if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
              (s : ℕ) ≤ (d ⟨0, by omega⟩ (Fin.last n) : ℕ) then
            crpProb k m Finset.univ d else 0) -
        (∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
          if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
              (s : ℕ) + 1 ≤ (d ⟨0, by omega⟩ (Fin.last n) : ℕ) then
            crpProb k m Finset.univ d else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hcast : ∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j
      · by_cases heq : d ⟨0, by omega⟩ (Fin.last n) = s
        · have hge : (s : ℕ) ≤ (d ⟨0, by omega⟩ (Fin.last n) : ℕ) := by rw [heq]
          have hgt : ¬ (s : ℕ) + 1 ≤ (d ⟨0, by omega⟩ (Fin.last n) : ℕ) := by
            rw [heq]; omega
          rw [ite_true_of ⟨hcast, heq⟩, ite_true_of ⟨hcast, hge⟩,
            ite_false_of (fun h ↦ hgt h.2), sub_zero]
        · have hne_val : (d ⟨0, by omega⟩ (Fin.last n) : ℕ) ≠ (s : ℕ) :=
            fun h ↦ heq (Fin.ext h)
          by_cases hge : (s : ℕ) ≤ (d ⟨0, by omega⟩ (Fin.last n) : ℕ)
          · have hgt : (s : ℕ) + 1 ≤ (d ⟨0, by omega⟩ (Fin.last n) : ℕ) := by omega
            rw [ite_false_of (fun h ↦ heq h.2), ite_true_of ⟨hcast, hge⟩,
              ite_true_of ⟨hcast, hgt⟩, sub_self]
          · have hgt : ¬ (s : ℕ) + 1 ≤ (d ⟨0, by omega⟩ (Fin.last n) : ℕ) := by omega
            rw [ite_false_of (fun h ↦ heq h.2), ite_false_of (fun h ↦ hge h.2),
              ite_false_of (fun h ↦ hgt h.2), sub_self]
      · rw [ite_false_of (fun h ↦ hcast h.1), ite_false_of (fun h ↦ hcast h.1),
          ite_false_of (fun h ↦ hcast h.1), sub_self]
    have hdiff_d2 :
        (∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
          if d₂ 0 1 = s then crpProb k m Finset.univ d₂ else 0) =
        (∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
          if (s : ℕ) ≤ (d₂ 0 1 : ℕ) then crpProb k m Finset.univ d₂ else 0) -
        (∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
          if (s : ℕ) + 1 ≤ (d₂ 0 1 : ℕ) then crpProb k m Finset.univ d₂ else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      by_cases heq : d₂ 0 1 = s
      · have hge : (s : ℕ) ≤ (d₂ 0 1 : ℕ) := by rw [heq]
        have hgt : ¬ (s : ℕ) + 1 ≤ (d₂ 0 1 : ℕ) := by rw [heq]; omega
        rw [ite_true_of heq, ite_true_of hge, ite_false_of hgt, sub_zero]
      · have hne_val : (d₂ 0 1 : ℕ) ≠ (s : ℕ) := fun h ↦ heq (Fin.ext h)
        by_cases hge : (s : ℕ) ≤ (d₂ 0 1 : ℕ)
        · have hgt : (s : ℕ) + 1 ≤ (d₂ 0 1 : ℕ) := by omega
          rw [ite_false_of heq, ite_true_of hge, ite_true_of hgt, sub_self]
        · have hgt : ¬ (s : ℕ) + 1 ≤ (d₂ 0 1 : ℕ) := by omega
          rw [ite_false_of heq, ite_false_of hge, ite_false_of hgt, sub_self]
    have hdiff_j :
        (∑ j : Fin n,
          if j = ⟨0, hn⟩ then 0 else if d₀ ⟨0, hn⟩ j = s then (1 : ℝ) else 0) =
        (∑ j : Fin n,
          if j = ⟨0, hn⟩ then 0 else
            if (s : ℕ) ≤ (d₀ ⟨0, hn⟩ j : ℕ) then (1 : ℝ) else 0) -
        (∑ j : Fin n,
          if j = ⟨0, hn⟩ then 0
          else if (s : ℕ) + 1 ≤ (d₀ ⟨0, hn⟩ j : ℕ) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = ⟨0, hn⟩
      · simp [hj]
      · rw [ite_false_of hj, ite_false_of hj, ite_false_of hj]
        by_cases heq : d₀ ⟨0, hn⟩ j = s
        · have hge : (s : ℕ) ≤ (d₀ ⟨0, hn⟩ j : ℕ) := by rw [heq]
          have hgt : ¬ (s : ℕ) + 1 ≤ (d₀ ⟨0, hn⟩ j : ℕ) := by rw [heq]; omega
          rw [ite_true_of heq, ite_true_of hge, ite_false_of hgt, sub_zero]
        · have hne_val : (d₀ ⟨0, hn⟩ j : ℕ) ≠ (s : ℕ) := fun h ↦ heq (Fin.ext h)
          by_cases hge : (s : ℕ) ≤ (d₀ ⟨0, hn⟩ j : ℕ)
          · have hgt : (s : ℕ) + 1 ≤ (d₀ ⟨0, hn⟩ j : ℕ) := by omega
            rw [ite_false_of heq, ite_true_of hge, ite_true_of hgt, sub_self]
          · have hgt : ¬ (s : ℕ) + 1 ≤ (d₀ ⟨0, hn⟩ j : ℕ) := by omega
            rw [ite_false_of heq, ite_false_of hge, ite_false_of hgt, sub_self]
    rw [hdiff_LHS, h1, h2, hdiff_d2, hdiff_j]
    ring

end CRPInsertionSum

end ProbabilityTheory
