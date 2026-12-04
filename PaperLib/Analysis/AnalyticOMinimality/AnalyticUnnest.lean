module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticFamily

import Mathlib.Analysis.Analytic.Constructions

/-!
# Projective Analytic Unnesting for `Real.anDivRootFamily`

Provides projective analytic representations (`TupleProjRep`, `ProjRep`) over compact unit cubes
for rational/analytic combinations of `Real.anDivRootFamily` term functions, closing under
projections, constants, addition, multiplication, `Real.wResDivFun`, and `Real.wInvFun`.
Used by `AnalyticQE` to reduce `Real.anDivRootFamily`-existential sets to `AnalyticProj`.
-/

@[expose] public section

namespace FirstOrder.Language

/-- Decodes projective parameter coordinates `pq ∈ [-1, 1]^{n + n}` into `ℝ^n`. -/
noncomputable def decodeParam {n : ℕ} (pq : Fin (n + n) → ℝ) : Fin n → ℝ :=
  fun i ↦ pq (Fin.castAdd n i) / pq (Fin.natAdd n i)

@[simp] lemma decodeParam_apply {n : ℕ} (pq : Fin (n + n) → ℝ) (i : Fin n) :
    decodeParam pq i = pq (Fin.castAdd n i) / pq (Fin.natAdd n i) := rfl

/-- Decodes projective witness coordinates `rs ∈ [-1, 1]^{m + m}` into `ℝ^m`. -/
noncomputable def decodeWit {m : ℕ} (rs : Fin (m + m) → ℝ) : Fin m → ℝ :=
  fun j ↦ rs (Fin.castAdd m j) / rs (Fin.natAdd m j)

@[simp] lemma decodeWit_apply {m : ℕ} (rs : Fin (m + m) → ℝ) (j : Fin m) :
    decodeWit rs j = rs (Fin.castAdd m j) / rs (Fin.natAdd m j) := rfl

/-- Projective analytic unnesting of a `k`-tuple of functions `(Fin (n + m) → ℝ) → ℝ`:
finitely many analytic branches over `unitCube (n + n) ×ˢ unitCube ((m + m) + K b)` representing
each function as a ratio `P b idx / Q b idx` with `Q b idx ≠ 0`. -/
def TupleProjRep {n m k : ℕ} (τ : Fin k → (Fin (n + m) → ℝ) → ℝ) : Prop :=
  ∃ (B : ℕ) (K pF qG : Fin B → ℕ)
    (F : ∀ b, Fin (pF b) → (Fin (n + n) → ℝ) × (Fin ((m + m) + K b) → ℝ) → ℝ)
    (G : ∀ b, Fin (qG b) → (Fin (n + n) → ℝ) × (Fin ((m + m) + K b) → ℝ) → ℝ)
    (P Q : ∀ b, Fin k → (Fin (n + n) → ℝ) × (Fin ((m + m) + K b) → ℝ) → ℝ),
    (∀ b u, AnalyticOnNhd ℝ (F b u)
      (Real.unitCube (n + n) ×ˢ Real.unitCube ((m + m) + K b))) ∧
    (∀ b v, AnalyticOnNhd ℝ (G b v)
      (Real.unitCube (n + n) ×ˢ Real.unitCube ((m + m) + K b))) ∧
    (∀ b idx, AnalyticOnNhd ℝ (P b idx)
      (Real.unitCube (n + n) ×ˢ Real.unitCube ((m + m) + K b))) ∧
    (∀ b idx, AnalyticOnNhd ℝ (Q b idx)
      (Real.unitCube (n + n) ×ˢ Real.unitCube ((m + m) + K b))) ∧
    (∀ (b : Fin B) (pq : Fin (n + n) → ℝ) (rsw : Fin ((m + m) + K b) → ℝ),
      pq ∈ Real.unitCube (n + n) → rsw ∈ Real.unitCube ((m + m) + K b) →
      (∀ i : Fin n, pq (Fin.natAdd n i) ≠ 0) →
      (∀ j : Fin m, 0 < rsw (Fin.castAdd (K b) (Fin.natAdd m j))) →
      (∀ u, F b u (pq, rsw) = 0) → (∀ v, 0 < G b v (pq, rsw)) →
      ∀ idx : Fin k, Q b idx (pq, rsw) ≠ 0 ∧
        τ idx (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K b)))) =
          P b idx (pq, rsw) / Q b idx (pq, rsw)) ∧
    (∀ (pq : Fin (n + n) → ℝ) (rs : Fin (m + m) → ℝ),
      pq ∈ Real.unitCube (n + n) → rs ∈ Real.unitCube (m + m) →
      (∀ i : Fin n, pq (Fin.natAdd n i) ≠ 0) →
      (∀ j : Fin m, 0 < rs (Fin.natAdd m j)) →
      ∃ (b : Fin B) (w : Fin (K b) → ℝ),
        w ∈ Real.unitCube (K b) ∧
        (∀ u, F b u (pq, Fin.append rs w) = 0) ∧
        (∀ v, 0 < G b v (pq, Fin.append rs w)))

/-- Projective analytic unnesting of a single function `(Fin (n + m) → ℝ) → ℝ`. -/
def ProjRep {n m : ℕ} (τ : (Fin (n + m) → ℝ) → ℝ) : Prop :=
  TupleProjRep (n := n) (m := m) (k := 1) ![τ]

lemma projRep_iff {n m : ℕ} {τ : (Fin (n + m) → ℝ) → ℝ} :
    ProjRep τ ↔ TupleProjRep (n := n) (m := m) (k := 1) ![τ] := Iff.rfl

lemma mem_unitCube_append {a b : ℕ} {x : Fin a → ℝ} {y : Fin b → ℝ}
    (hx : x ∈ Real.unitCube a) (hy : y ∈ Real.unitCube b) :
    Fin.append x y ∈ Real.unitCube (a + b) := by
  rw [Real.mem_unitCube_iff]
  intro i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · simpa using (Real.mem_unitCube_iff.mp hx) i₁
  · simpa using (Real.mem_unitCube_iff.mp hy) i₂

lemma analyticAt_coord_fst {a b : ℕ} (i : Fin a)
    (pt : (Fin a → ℝ) × (Fin b → ℝ)) :
    AnalyticAt ℝ (fun q : (Fin a → ℝ) × (Fin b → ℝ) ↦ q.1 i) pt := by
  convert ((ContinuousLinearMap.proj (R := ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin a → ℝ) (Fin b → ℝ))).analyticAt pt using 1
  ext q; rfl

lemma analyticAt_coord_snd {a b : ℕ} (j : Fin b)
    (pt : (Fin a → ℝ) × (Fin b → ℝ)) :
    AnalyticAt ℝ (fun q : (Fin a → ℝ) × (Fin b → ℝ) ↦ q.2 j) pt := by
  convert ((ContinuousLinearMap.proj (R := ℝ) j).comp
    (ContinuousLinearMap.snd ℝ (Fin a → ℝ) (Fin b → ℝ))).analyticAt pt using 1
  ext q; rfl

lemma analyticAt_recoord_snd {a b c : ℕ} (σ : Fin b → Fin c)
    (pt : (Fin a → ℝ) × (Fin c → ℝ)) :
    AnalyticAt ℝ (fun q : (Fin a → ℝ) × (Fin c → ℝ) ↦ (q.1, q.2 ∘ σ)) pt :=
  analyticAt_fst.prod (analyticAt_pi_iff.mpr fun j ↦ analyticAt_coord_snd (σ j) pt)

lemma analyticAt_comp_recoord_snd {a b c : ℕ} {f : (Fin a → ℝ) × (Fin b → ℝ) → ℝ}
    (σ : Fin b → Fin c) {pt : (Fin a → ℝ) × (Fin c → ℝ)}
    (hf : AnalyticAt ℝ f (pt.1, pt.2 ∘ σ)) :
    AnalyticAt ℝ (fun q : (Fin a → ℝ) × (Fin c → ℝ) ↦ f (q.1, q.2 ∘ σ)) pt :=
  hf.comp (f := fun q : (Fin a → ℝ) × (Fin c → ℝ) ↦ (q.1, q.2 ∘ σ))
    (analyticAt_recoord_snd σ pt)

lemma mapsTo_recoord_unitCube {a b c : ℕ} (σ : Fin b → Fin c) :
    Set.MapsTo (fun q : (Fin a → ℝ) × (Fin c → ℝ) ↦ (q.1, q.2 ∘ σ))
      (Real.unitCube a ×ˢ Real.unitCube c) (Real.unitCube a ×ˢ Real.unitCube b) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨hx, Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hy) (σ j)⟩

lemma analyticAt_fin_snoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : Fin k → E → ℝ} {a : E → ℝ} {x : E}
    (hf : ∀ i, AnalyticAt ℝ (f i) x) (ha : AnalyticAt ℝ a x) (u : Fin (k + 1)) :
    AnalyticAt ℝ (fun pt ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ f i pt) (a pt) u) x := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) u
  · simpa only [Fin.snoc_last] using ha
  · simpa only [Fin.snoc_castSucc] using hf i

lemma fin_snoc_apply_prop {k : ℕ} {P : ℝ → Prop} {f : Fin k → ℝ} {a : ℝ}
    (hf : ∀ i, P (f i)) (ha : P a) (u : Fin (k + 1)) :
    P (Fin.snoc (α := fun _ ↦ ℝ) f a u) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) u
  · simpa only [Fin.snoc_last] using ha
  · simpa only [Fin.snoc_castSucc] using hf i

lemma tupleProjRep_nil {n m : ℕ} :
    TupleProjRep (n := n) (m := m) (k := 0) Fin.elim0 := by
  refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    fun _ u ↦ Fin.elim0 u, fun _ v ↦ Fin.elim0 v,
    fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i,
    fun _ u ↦ Fin.elim0 u, fun _ v ↦ Fin.elim0 v,
    fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i,
    fun _ _ _ _ _ _ _ _ _ i ↦ Fin.elim0 i, ?_⟩
  intro pq rs _ _ _ _
  exact ⟨0, 0, Real.mem_unitCube_iff.mpr fun i ↦ Fin.elim0 i,
    fun u ↦ Fin.elim0 u, fun v ↦ Fin.elim0 v⟩

/-- Combine projective representations of two function tuples into one for `Fin.append`. -/
lemma tupleProjRep_append {n m k₁ k₂ : ℕ}
    {τ₁ : Fin k₁ → (Fin (n + m) → ℝ) → ℝ}
    {τ₂ : Fin k₂ → (Fin (n + m) → ℝ) → ℝ}
    (h₁ : TupleProjRep τ₁) (h₂ : TupleProjRep τ₂) :
    TupleProjRep (Fin.append τ₁ τ₂) := by
  rcases h₁ with
    ⟨B₁, K₁, p₁, q₁, F₁, G₁, P₁, Q₁, hF₁, hG₁, hP₁, hQ₁, hsound₁, hcomp₁⟩
  rcases h₂ with
    ⟨B₂, K₂, p₂, q₂, F₂, G₂, P₂, Q₂, hF₂, hG₂, hP₂, hQ₂, hsound₂, hcomp₂⟩
  let eB : Fin (B₁ * B₂) ≃ Fin B₁ × Fin B₂ := finProdFinEquiv.symm
  let K : Fin (B₁ * B₂) → ℕ := fun b ↦ K₁ (eB b).1 + K₂ (eB b).2
  -- Coordinate maps extracting `(rs, w₁)` and `(rs, w₂)` from `(rs, (w₁, w₂))`.
  let σ₁ : ∀ b, Fin ((m + m) + K₁ (eB b).1) → Fin ((m + m) + K b) := fun b ↦
    Fin.addCases (Fin.castAdd (K b)) (fun j ↦ Fin.natAdd (m + m) (Fin.castAdd (K₂ (eB b).2) j))
  let σ₂ : ∀ b, Fin ((m + m) + K₂ (eB b).2) → Fin ((m + m) + K b) := fun b ↦
    Fin.addCases (Fin.castAdd (K b)) (fun j ↦ Fin.natAdd (m + m) (Fin.natAdd (K₁ (eB b).1) j))
  have hσ₁_rs : ∀ b (z : Fin ((m + m) + K b) → ℝ),
      (z ∘ σ₁ b) ∘ Fin.castAdd (K₁ (eB b).1) = z ∘ Fin.castAdd (K b) := fun b z ↦ by
    ext j; simp [σ₁]
  have hσ₂_rs : ∀ b (z : Fin ((m + m) + K b) → ℝ),
      (z ∘ σ₂ b) ∘ Fin.castAdd (K₂ (eB b).2) = z ∘ Fin.castAdd (K b) := fun b z ↦ by
    ext j; simp [σ₂]
  have hσ₁_app : ∀ b (rs : Fin (m + m) → ℝ) (w₁ : Fin (K₁ (eB b).1) → ℝ)
      (w₂ : Fin (K₂ (eB b).2) → ℝ),
      Fin.append rs (Fin.append w₁ w₂) ∘ σ₁ b = Fin.append rs w₁ :=
    fun b rs w₁ w₂ ↦ by
      ext j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp [σ₁, K]
  have hσ₂_app : ∀ b (rs : Fin (m + m) → ℝ) (w₁ : Fin (K₁ (eB b).1) → ℝ)
      (w₂ : Fin (K₂ (eB b).2) → ℝ),
      Fin.append rs (Fin.append w₁ w₂) ∘ σ₂ b = Fin.append rs w₂ :=
    fun b rs w₁ w₂ ↦ by
      ext j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp [σ₂, K]
  let F : ∀ b, Fin (p₁ (eB b).1 + p₂ (eB b).2) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K b) → ℝ) → ℝ := fun b ↦
    Fin.addCases (fun u pt ↦ F₁ (eB b).1 u (pt.1, pt.2 ∘ σ₁ b))
      (fun u pt ↦ F₂ (eB b).2 u (pt.1, pt.2 ∘ σ₂ b))
  let G : ∀ b, Fin (q₁ (eB b).1 + q₂ (eB b).2) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K b) → ℝ) → ℝ := fun b ↦
    Fin.addCases (fun v pt ↦ G₁ (eB b).1 v (pt.1, pt.2 ∘ σ₁ b))
      (fun v pt ↦ G₂ (eB b).2 v (pt.1, pt.2 ∘ σ₂ b))
  let P : ∀ b, Fin (k₁ + k₂) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K b) → ℝ) → ℝ := fun b ↦
    Fin.addCases (fun idx pt ↦ P₁ (eB b).1 idx (pt.1, pt.2 ∘ σ₁ b))
      (fun idx pt ↦ P₂ (eB b).2 idx (pt.1, pt.2 ∘ σ₂ b))
  let Q : ∀ b, Fin (k₁ + k₂) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K b) → ℝ) → ℝ := fun b ↦
    Fin.addCases (fun idx pt ↦ Q₁ (eB b).1 idx (pt.1, pt.2 ∘ σ₁ b))
      (fun idx pt ↦ Q₂ (eB b).2 idx (pt.1, pt.2 ∘ σ₂ b))
  refine ⟨B₁ * B₂, K, fun b ↦ p₁ (eB b).1 + p₂ (eB b).2,
    fun b ↦ q₁ (eB b).1 + q₂ (eB b).2, F, G, P, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b u pt hpt
    refine Fin.addCases (fun u₁ ↦ ?_) (fun u₂ ↦ ?_) u
    · simpa [F] using analyticAt_comp_recoord_snd (σ₁ b)
        (hF₁ (eB b).1 u₁ _ (mapsTo_recoord_unitCube (σ₁ b) hpt))
    · simpa [F] using analyticAt_comp_recoord_snd (σ₂ b)
        (hF₂ (eB b).2 u₂ _ (mapsTo_recoord_unitCube (σ₂ b) hpt))
  · intro b v pt hpt
    refine Fin.addCases (fun v₁ ↦ ?_) (fun v₂ ↦ ?_) v
    · simpa [G] using analyticAt_comp_recoord_snd (σ₁ b)
        (hG₁ (eB b).1 v₁ _ (mapsTo_recoord_unitCube (σ₁ b) hpt))
    · simpa [G] using analyticAt_comp_recoord_snd (σ₂ b)
        (hG₂ (eB b).2 v₂ _ (mapsTo_recoord_unitCube (σ₂ b) hpt))
  · intro b idx pt hpt
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) idx
    · simpa [P] using analyticAt_comp_recoord_snd (σ₁ b)
        (hP₁ (eB b).1 i₁ _ (mapsTo_recoord_unitCube (σ₁ b) hpt))
    · simpa [P] using analyticAt_comp_recoord_snd (σ₂ b)
        (hP₂ (eB b).2 i₂ _ (mapsTo_recoord_unitCube (σ₂ b) hpt))
  · intro b idx pt hpt
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) idx
    · simpa [Q] using analyticAt_comp_recoord_snd (σ₁ b)
        (hQ₁ (eB b).1 i₁ _ (mapsTo_recoord_unitCube (σ₁ b) hpt))
    · simpa [Q] using analyticAt_comp_recoord_snd (σ₂ b)
        (hQ₂ (eB b).2 i₂ _ (mapsTo_recoord_unitCube (σ₂ b) hpt))
  · intro b pq rsw hpq hrsw hq hs hF0 hG0 idx
    have hrsw₁ : rsw ∘ σ₁ b ∈ Real.unitCube ((m + m) + K₁ (eB b).1) :=
      Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hrsw) (σ₁ b j)
    have hrsw₂ : rsw ∘ σ₂ b ∈ Real.unitCube ((m + m) + K₂ (eB b).2) :=
      Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hrsw) (σ₂ b j)
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) idx
    · have hs₁ : ∀ j : Fin m,
          0 < (rsw ∘ σ₁ b) (Fin.castAdd (K₁ (eB b).1) (Fin.natAdd m j)) :=
        fun j ↦ by simpa [σ₁] using hs j
      have hF₁0 : ∀ u, F₁ (eB b).1 u (pq, rsw ∘ σ₁ b) = 0 := fun u ↦ by
        simpa [F] using hF0 (Fin.castAdd (p₂ (eB b).2) u)
      have hG₁0 : ∀ v, 0 < G₁ (eB b).1 v (pq, rsw ∘ σ₁ b) := fun v ↦ by
        simpa [G] using hG0 (Fin.castAdd (q₂ (eB b).2) v)
      simpa [P, Q, hσ₁_rs] using
        hsound₁ (eB b).1 pq (rsw ∘ σ₁ b) hpq hrsw₁ hq hs₁ hF₁0 hG₁0 i₁
    · have hs₂ : ∀ j : Fin m,
          0 < (rsw ∘ σ₂ b) (Fin.castAdd (K₂ (eB b).2) (Fin.natAdd m j)) :=
        fun j ↦ by simpa [σ₂] using hs j
      have hF₂0 : ∀ u, F₂ (eB b).2 u (pq, rsw ∘ σ₂ b) = 0 := fun u ↦ by
        simpa [F] using hF0 (Fin.natAdd (p₁ (eB b).1) u)
      have hG₂0 : ∀ v, 0 < G₂ (eB b).2 v (pq, rsw ∘ σ₂ b) := fun v ↦ by
        simpa [G] using hG0 (Fin.natAdd (q₁ (eB b).1) v)
      simpa [P, Q, hσ₂_rs] using
        hsound₂ (eB b).2 pq (rsw ∘ σ₂ b) hpq hrsw₂ hq hs₂ hF₂0 hG₂0 i₂
  · intro pq rs hpq hrs hq hs
    obtain ⟨b₁, w₁, hw₁, hF₁0, hG₁0⟩ := hcomp₁ pq rs hpq hrs hq hs
    obtain ⟨b₂, w₂, hw₂, hF₂0, hG₂0⟩ := hcomp₂ pq rs hpq hrs hq hs
    let b : Fin (B₁ * B₂) := eB.symm (b₁, b₂)
    have hb : eB b = (b₁, b₂) := eB.apply_symm_apply (b₁, b₂)
    have hb₁ : (eB b).1 = b₁ := congrArg Prod.fst hb
    have hb₂ : (eB b).2 = b₂ := congrArg Prod.snd hb
    let w : Fin (K b) → ℝ := Fin.append (w₁ ∘ Fin.cast (congrArg K₁ hb₁))
      (w₂ ∘ Fin.cast (congrArg K₂ hb₂))
    have htrF₁ : ∀ (c₁ : Fin B₁) (hc : c₁ = b₁) (u₁ : Fin (p₁ c₁)),
        F₁ c₁ u₁ (pq, Fin.append rs (w₁ ∘ Fin.cast (congrArg K₁ hc))) = 0 := by
      rintro _ rfl u₁; simpa using hF₁0 u₁
    have htrF₂ : ∀ (c₂ : Fin B₂) (hc : c₂ = b₂) (u₂ : Fin (p₂ c₂)),
        F₂ c₂ u₂ (pq, Fin.append rs (w₂ ∘ Fin.cast (congrArg K₂ hc))) = 0 := by
      rintro _ rfl u₂; simpa using hF₂0 u₂
    have htrG₁ : ∀ (c₁ : Fin B₁) (hc : c₁ = b₁) (v₁ : Fin (q₁ c₁)),
        0 < G₁ c₁ v₁ (pq, Fin.append rs (w₁ ∘ Fin.cast (congrArg K₁ hc))) := by
      rintro _ rfl v₁; simpa using hG₁0 v₁
    have htrG₂ : ∀ (c₂ : Fin B₂) (hc : c₂ = b₂) (v₂ : Fin (q₂ c₂)),
        0 < G₂ c₂ v₂ (pq, Fin.append rs (w₂ ∘ Fin.cast (congrArg K₂ hc))) := by
      rintro _ rfl v₂; simpa using hG₂0 v₂
    refine ⟨b, w, mem_unitCube_append
      (Real.mem_unitCube_iff.mpr fun i ↦ (Real.mem_unitCube_iff.mp hw₁) _)
      (Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hw₂) _), ?_, ?_⟩
    · intro u
      refine Fin.addCases (fun u₁ ↦ ?_) (fun u₂ ↦ ?_) u
      · simp only [F, Fin.addCases_left, w, hσ₁_app]
        exact htrF₁ (eB b).1 hb₁ u₁
      · simp only [F, Fin.addCases_right, w, hσ₂_app]
        exact htrF₂ (eB b).2 hb₂ u₂
    · intro v
      refine Fin.addCases (fun v₁ ↦ ?_) (fun v₂ ↦ ?_) v
      · simp only [G, Fin.addCases_left, w, hσ₁_app]
        exact htrG₁ (eB b).1 hb₁ v₁
      · simp only [G, Fin.addCases_right, w, hσ₂_app]
        exact htrG₂ (eB b).2 hb₂ v₂

lemma tupleProjRep_of_forall {n m : ℕ} :
    ∀ {k : ℕ} {τ : Fin k → (Fin (n + m) → ℝ) → ℝ},
      (∀ i : Fin k, ProjRep (τ i)) → TupleProjRep τ
  | 0, τ, _ => by
    have heq : τ = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rw [heq]; exact tupleProjRep_nil
  | k + 1, τ, hτ => by
    have hinit : TupleProjRep (Fin.init τ) := tupleProjRep_of_forall fun i ↦ hτ i.castSucc
    have hlast : TupleProjRep ![τ (Fin.last k)] := hτ (Fin.last k)
    have happ := tupleProjRep_append hinit hlast
    have heq : Fin.append (Fin.init τ) ![τ (Fin.last k)] = τ := by
      ext i x
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [show Fin.last k = Fin.natAdd k 0 by ext; simp, Fin.append_right]; rfl
      · rw [show j.castSucc = Fin.castAdd 1 j by ext; rfl, Fin.append_left]; rfl
    rwa [heq] at happ

lemma projRep_proj {n m : ℕ} (i : Fin (n + m)) :
    ProjRep (n := n) (m := m) (fun x ↦ x i) := by
  refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) i
  · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
      fun _ u ↦ Fin.elim0 u, fun _ v ↦ Fin.elim0 v,
      fun _ _ pt ↦ pt.1 (Fin.castAdd n i₁), fun _ _ pt ↦ pt.1 (Fin.natAdd n i₁),
      fun _ u ↦ Fin.elim0 u, fun _ v ↦ Fin.elim0 v,
      fun _ _ pt _ ↦ analyticAt_coord_fst _ pt, fun _ _ pt _ ↦ analyticAt_coord_fst _ pt,
      ?_, ?_⟩
    · intro _ pq rsw _ _ hq _ _ _ idx
      fin_cases idx
      exact ⟨hq i₁, by simp [decodeParam]⟩
    · intro _ _ _ _ _ _
      exact ⟨0, 0, Real.mem_unitCube_iff.mpr fun u ↦ Fin.elim0 u,
        fun u ↦ Fin.elim0 u, fun v ↦ Fin.elim0 v⟩
  · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
      fun _ u ↦ Fin.elim0 u, fun _ v ↦ Fin.elim0 v,
      fun _ _ pt ↦ pt.2 (Fin.castAdd 0 (Fin.castAdd m j₁)),
      fun _ _ pt ↦ pt.2 (Fin.castAdd 0 (Fin.natAdd m j₁)),
      fun _ u ↦ Fin.elim0 u, fun _ v ↦ Fin.elim0 v,
      fun _ _ pt _ ↦ analyticAt_coord_snd _ pt, fun _ _ pt _ ↦ analyticAt_coord_snd _ pt,
      ?_, ?_⟩
    · intro _ pq rsw _ _ _ hs _ _ idx
      fin_cases idx
      exact ⟨ne_of_gt (hs j₁), by simp [decodeWit]⟩
    · intro _ _ _ _ _ _
      exact ⟨0, 0, Real.mem_unitCube_iff.mpr fun u ↦ Fin.elim0 u,
        fun u ↦ Fin.elim0 u, fun v ↦ Fin.elim0 v⟩

lemma projRep_const {n m : ℕ} (r : ℝ) :
    ProjRep (n := n) (m := m) (fun _ ↦ r) := by
  refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    fun _ u ↦ Fin.elim0 u, fun _ v ↦ Fin.elim0 v,
    fun _ _ _ ↦ r, fun _ _ _ ↦ 1,
    fun _ u ↦ Fin.elim0 u, fun _ v ↦ Fin.elim0 v,
    fun _ _ _ _ ↦ analyticAt_const, fun _ _ _ _ ↦ analyticAt_const,
    ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ idx; fin_cases idx; exact ⟨one_ne_zero, by simp⟩
  · intro _ _ _ _ _ _
    exact ⟨0, 0, Real.mem_unitCube_iff.mpr fun u ↦ Fin.elim0 u,
      fun u ↦ Fin.elim0 u, fun v ↦ Fin.elim0 v⟩

lemma projRep_add {n m : ℕ} {f g : (Fin (n + m) → ℝ) → ℝ}
    (hf : ProjRep f) (hg : ProjRep g) : ProjRep (fun x ↦ f x + g x) := by
  rcases tupleProjRep_append hf hg with
    ⟨B, K, pF, qG, F, G, P, Q, hF, hG, hP, hQ, hsound, hcomp⟩
  refine ⟨B, K, pF, qG, F, G,
    fun b _ pt ↦ P b 0 pt * Q b 1 pt + P b 1 pt * Q b 0 pt,
    fun b _ pt ↦ Q b 0 pt * Q b 1 pt,
    hF, hG,
    fun b _ pt hpt ↦ ((hP b 0 pt hpt).mul (hQ b 1 pt hpt)).add
      ((hP b 1 pt hpt).mul (hQ b 0 pt hpt)),
    fun b _ pt hpt ↦ (hQ b 0 pt hpt).mul (hQ b 1 pt hpt),
    ?_, hcomp⟩
  intro b pq rsw hpq hrsw hq hs hF0 hG0 idx
  fin_cases idx
  obtain ⟨hQ0, hval0⟩ := hsound b pq rsw hpq hrsw hq hs hF0 hG0 0
  obtain ⟨hQ1, hval1⟩ := hsound b pq rsw hpq hrsw hq hs hF0 hG0 1
  refine ⟨mul_ne_zero hQ0 hQ1, ?_⟩
  change f _ + g _ = _
  have hv0 : f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K b)))) =
      P b 0 (pq, rsw) / Q b 0 (pq, rsw) := hval0
  have hv1 : g (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K b)))) =
      P b 1 (pq, rsw) / Q b 1 (pq, rsw) := hval1
  rw [hv0, hv1, div_add_div _ _ hQ0 hQ1]; ring

lemma projRep_mul {n m : ℕ} {f g : (Fin (n + m) → ℝ) → ℝ}
    (hf : ProjRep f) (hg : ProjRep g) : ProjRep (fun x ↦ f x * g x) := by
  rcases tupleProjRep_append hf hg with
    ⟨B, K, pF, qG, F, G, P, Q, hF, hG, hP, hQ, hsound, hcomp⟩
  refine ⟨B, K, pF, qG, F, G,
    fun b _ pt ↦ P b 0 pt * P b 1 pt,
    fun b _ pt ↦ Q b 0 pt * Q b 1 pt,
    hF, hG,
    fun b _ pt hpt ↦ (hP b 0 pt hpt).mul (hP b 1 pt hpt),
    fun b _ pt hpt ↦ (hQ b 0 pt hpt).mul (hQ b 1 pt hpt),
    ?_, hcomp⟩
  intro b pq rsw hpq hrsw hq hs hF0 hG0 idx
  fin_cases idx
  obtain ⟨hQ0, hval0⟩ := hsound b pq rsw hpq hrsw hq hs hF0 hG0 0
  obtain ⟨hQ1, hval1⟩ := hsound b pq rsw hpq hrsw hq hs hF0 hG0 1
  refine ⟨mul_ne_zero hQ0 hQ1, ?_⟩
  change f _ * g _ = _
  have hv0 : f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K b)))) =
      P b 0 (pq, rsw) / Q b 0 (pq, rsw) := hval0
  have hv1 : g (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K b)))) =
      P b 1 (pq, rsw) / Q b 1 (pq, rsw) := hval1
  rw [hv0, hv1, div_mul_div_comm]

/-- Helper for projective unnesting of `Real.wResDivFun` on two represented functions. -/
lemma projRep_restrictedDiv {n m : ℕ} {f g : (Fin (n + m) → ℝ) → ℝ}
    (hf : ProjRep f) (hg : ProjRep g) :
    ProjRep (fun x ↦ Real.wResDivFun ![f x, g x]) := by
  rcases tupleProjRep_append hf hg with
    ⟨B, K, pF, qG, F, G, P, Q, hF, hG, hP, hQ, hsound, hcomp⟩
  let eB : Fin (B * 4) ≃ Fin B × Fin 4 := finProdFinEquiv.symm
  let K' : Fin (B * 4) → ℕ := fun idx ↦
    if (eB idx).2 = 0 ∨ (eB idx).2 = 1 then K (eB idx).1 else K (eB idx).1 + 1
  let pF' : Fin (B * 4) → ℕ := fun idx ↦
    if (eB idx).2 = 1 then pF (eB idx).1 else pF (eB idx).1 + 1
  let qG' : Fin (B * 4) → ℕ := fun idx ↦
    if (eB idx).2 = 0 then qG (eB idx).1 else qG (eB idx).1 + 1
  let π : ∀ idx, Fin ((m + m) + K (eB idx).1) → Fin ((m + m) + K' idx) := fun idx ↦
    if h : (eB idx).2 = 0 ∨ (eB idx).2 = 1 then
      fun j ↦ Fin.cast (by simp [K', h]) j
    else
      fun j ↦ Fin.cast (by simp [K', h, Nat.add_assoc]) (Fin.castAdd 1 j)
  let lastIdx : ∀ idx, ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) → Fin ((m + m) + K' idx) :=
    fun idx h ↦ Fin.cast (by simp [K', h, Nat.add_assoc]) (Fin.last ((m + m) + K (eB idx).1))
  let Afun : ∀ b, (Fin (n + n) → ℝ) × (Fin ((m + m) + K b) → ℝ) → ℝ :=
    fun b pt ↦ P b 0 pt * Q b 1 pt
  let Bfun : ∀ b, (Fin (n + n) → ℝ) × (Fin ((m + m) + K b) → ℝ) → ℝ :=
    fun b pt ↦ P b 1 pt * Q b 0 pt
  have hA_an : ∀ b, AnalyticOnNhd ℝ (Afun b)
      (Real.unitCube (n + n) ×ˢ Real.unitCube ((m + m) + K b)) := fun b pt hpt ↦
    (hP b 0 pt hpt).mul (hQ b 1 pt hpt)
  have hB_an : ∀ b, AnalyticOnNhd ℝ (Bfun b)
      (Real.unitCube (n + n) ×ˢ Real.unitCube ((m + m) + K b)) := fun b pt hpt ↦
    (hP b 1 pt hpt).mul (hQ b 0 pt hpt)
  let F' : ∀ idx, Fin (pF' idx) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx u pt ↦
    if h1 : (eB idx).2 = 1 then
      F (eB idx).1 (Fin.cast (by simp [pF', h1]) u) (pt.1, pt.2 ∘ π idx)
    else if h0 : (eB idx).2 = 0 then
      (Fin.snoc (α := fun _ ↦ ℝ) (fun u₀ ↦ F (eB idx).1 u₀ (pt.1, pt.2 ∘ π idx))
        (Bfun (eB idx).1 (pt.1, pt.2 ∘ π idx))) (Fin.cast (by simp [pF', h1]) u)
    else
      have h01 : ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) := by tauto
      (Fin.snoc (α := fun _ ↦ ℝ) (fun u₀ ↦ F (eB idx).1 u₀ (pt.1, pt.2 ∘ π idx))
        (Bfun (eB idx).1 (pt.1, pt.2 ∘ π idx) * pt.2 (lastIdx idx h01) -
          Afun (eB idx).1 (pt.1, pt.2 ∘ π idx))) (Fin.cast (by simp [pF', h1]) u)
  let G' : ∀ idx, Fin (qG' idx) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx v pt ↦
    if h0 : (eB idx).2 = 0 then
      G (eB idx).1 (Fin.cast (by simp [qG', h0]) v) (pt.1, pt.2 ∘ π idx)
    else if (eB idx).2 = 1 then
      (Fin.snoc (α := fun _ ↦ ℝ) (fun v₀ ↦ G (eB idx).1 v₀ (pt.1, pt.2 ∘ π idx))
        ((Afun (eB idx).1 (pt.1, pt.2 ∘ π idx)) ^ 2 -
          (Bfun (eB idx).1 (pt.1, pt.2 ∘ π idx)) ^ 2)) (Fin.cast (by simp [qG', h0]) v)
    else if (eB idx).2 = 2 then
      (Fin.snoc (α := fun _ ↦ ℝ) (fun v₀ ↦ G (eB idx).1 v₀ (pt.1, pt.2 ∘ π idx))
        (Bfun (eB idx).1 (pt.1, pt.2 ∘ π idx))) (Fin.cast (by simp [qG', h0]) v)
    else
      (Fin.snoc (α := fun _ ↦ ℝ) (fun v₀ ↦ G (eB idx).1 v₀ (pt.1, pt.2 ∘ π idx))
        (-Bfun (eB idx).1 (pt.1, pt.2 ∘ π idx))) (Fin.cast (by simp [qG', h0]) v)
  let P' : ∀ idx, Fin 1 →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx _ pt ↦
    if h : (eB idx).2 = 0 ∨ (eB idx).2 = 1 then 0 else pt.2 (lastIdx idx h)
  let Q' : ∀ idx, Fin 1 →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun _ _ _ ↦ 1
  have hπ_rs : ∀ idx (z : Fin ((m + m) + K' idx) → ℝ),
      (z ∘ π idx) ∘ Fin.castAdd (K (eB idx).1) = z ∘ Fin.castAdd (K' idx) := fun idx z ↦ by
    ext j
    change z (π idx (Fin.castAdd (K (eB idx).1) j)) = z (Fin.castAdd (K' idx) j)
    congr 1; ext
    by_cases h : (eB idx).2 = 0 ∨ (eB idx).2 = 1 <;> simp [π, h]
  refine ⟨B * 4, K', pF', qG', F', G', P', Q', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx u pt hpt
    have hmem := mapsTo_recoord_unitCube (π idx) hpt
    by_cases h1 : (eB idx).2 = 1
    · simp only [F', dite_eq_left h1]
      exact analyticAt_comp_recoord_snd (π idx) (hF (eB idx).1 _ _ hmem)
    · by_cases h0 : (eB idx).2 = 0
      · simp only [F', dite_eq_right h1, dite_eq_left h0]
        exact analyticAt_fin_snoc
          (fun u₀ ↦ analyticAt_comp_recoord_snd (π idx) (hF (eB idx).1 u₀ _ hmem))
          (analyticAt_comp_recoord_snd (π idx) (hB_an (eB idx).1 _ hmem)) _
      · simp only [F', dite_eq_right h1, dite_eq_right h0]
        exact analyticAt_fin_snoc
          (fun u₀ ↦ analyticAt_comp_recoord_snd (π idx) (hF (eB idx).1 u₀ _ hmem))
          (((analyticAt_comp_recoord_snd (π idx) (hB_an (eB idx).1 _ hmem)).mul
            (analyticAt_coord_snd _ pt)).sub
              (analyticAt_comp_recoord_snd (π idx) (hA_an (eB idx).1 _ hmem))) _
  · intro idx v pt hpt
    have hmem := mapsTo_recoord_unitCube (π idx) hpt
    by_cases h0 : (eB idx).2 = 0
    · simp only [G', dite_eq_left h0]
      exact analyticAt_comp_recoord_snd (π idx) (hG (eB idx).1 _ _ hmem)
    · by_cases h1 : (eB idx).2 = 1
      · simp only [G', dite_eq_right h0, ite_eq_left h1]
        exact analyticAt_fin_snoc
          (fun v₀ ↦ analyticAt_comp_recoord_snd (π idx) (hG (eB idx).1 v₀ _ hmem))
          (((analyticAt_comp_recoord_snd (π idx) (hA_an (eB idx).1 _ hmem)).pow 2).sub
            ((analyticAt_comp_recoord_snd (π idx) (hB_an (eB idx).1 _ hmem)).pow 2)) _
      · by_cases h2 : (eB idx).2 = 2
        · simp only [G', dite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
          exact analyticAt_fin_snoc
            (fun v₀ ↦ analyticAt_comp_recoord_snd (π idx) (hG (eB idx).1 v₀ _ hmem))
            (analyticAt_comp_recoord_snd (π idx) (hB_an (eB idx).1 _ hmem)) _
        · simp only [G', dite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
          exact analyticAt_fin_snoc
            (fun v₀ ↦ analyticAt_comp_recoord_snd (π idx) (hG (eB idx).1 v₀ _ hmem))
            (analyticAt_comp_recoord_snd (π idx) (hB_an (eB idx).1 _ hmem)).neg _
  · intro idx _ pt _
    by_cases h : (eB idx).2 = 0 ∨ (eB idx).2 = 1
    · simp only [P', dite_eq_left h]; exact analyticAt_const
    · simp only [P', dite_eq_right h]; exact analyticAt_coord_snd _ pt
  · intro _ _ _ _; exact analyticAt_const
  · intro idx pq rsw hpq hrsw hq hs hF0 hG0 i
    fin_cases i
    refine ⟨one_ne_zero, ?_⟩
    let rsw₀ := rsw ∘ π idx
    have hrsw₀ : rsw₀ ∈ Real.unitCube ((m + m) + K (eB idx).1) :=
      Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hrsw) (π idx j)
    have hs₀ : ∀ j : Fin m, 0 < rsw₀ (Fin.castAdd (K (eB idx).1) (Fin.natAdd m j)) := fun j ↦ by
      have h1 := congrFun (hπ_rs idx rsw) (Fin.natAdd m j)
      dsimp only [Function.comp_apply] at h1
      dsimp only [rsw₀, Function.comp_apply]; rw [h1]; exact hs j
    have hbase : (∀ u, F (eB idx).1 u (pq, rsw₀) = 0) →
        (∀ v, 0 < G (eB idx).1 v (pq, rsw₀)) →
        Q (eB idx).1 0 (pq, rsw₀) ≠ 0 ∧ Q (eB idx).1 1 (pq, rsw₀) ≠ 0 ∧
        f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx)))) =
          P (eB idx).1 0 (pq, rsw₀) / Q (eB idx).1 0 (pq, rsw₀) ∧
        g (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx)))) =
          P (eB idx).1 1 (pq, rsw₀) / Q (eB idx).1 1 (pq, rsw₀) := fun hF₀ hG₀ ↦ by
      obtain ⟨hQ0, hv0⟩ := hsound (eB idx).1 pq rsw₀ hpq hrsw₀ hq hs₀ hF₀ hG₀ 0
      obtain ⟨hQ1, hv1⟩ := hsound (eB idx).1 pq rsw₀ hpq hrsw₀ hq hs₀ hF₀ hG₀ 1
      rw [hπ_rs] at hv0 hv1
      exact ⟨hQ0, hQ1, hv0, hv1⟩
    by_cases h0 : (eB idx).2 = 0
    · have h1 : (eB idx).2 ≠ 1 := by simp [h0]
      have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw₀) = 0 := fun u ↦ by
        have := hF0 (Fin.cast (by simp [pF', h1]) u.castSucc)
        simp only [F', dite_eq_right h1, dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self,
          Fin.snoc_castSucc] at this
        exact this
      have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw₀) := fun v ↦ by
        have := hG0 (Fin.cast (by simp [qG', h0]) v)
        simp only [G', dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self] at this
        exact this
      have hB0 : Bfun (eB idx).1 (pq, rsw₀) = 0 := by
        have := hF0 (Fin.cast (by simp [pF', h1]) (Fin.last (pF (eB idx).1)))
        simp only [F', dite_eq_right h1, dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self,
          Fin.snoc_last] at this
        exact this
      obtain ⟨hQ0, _, _, hv1⟩ := hbase hF₀ hG₀
      have hP10 : P (eB idx).1 1 (pq, rsw₀) = 0 := (mul_eq_zero.mp hB0).resolve_right hQ0
      have hg0 : g (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx)))) = 0 := by
        rw [hv1, hP10, zero_div]
      simp [P', Q', h0, hg0]
    · by_cases h1 : (eB idx).2 = 1
      · have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw₀) = 0 := fun u ↦ by
          have := hF0 (Fin.cast (by simp [pF', h1]) u)
          simp only [F', dite_eq_left h1, Fin.cast_cast, Fin.cast_eq_self] at this
          exact this
        have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw₀) := fun v ↦ by
          have := hG0 (Fin.cast (by simp [qG', h0]) v.castSucc)
          simp only [G', dite_eq_right h0, ite_eq_left h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_castSucc] at this
          exact this
        have hgt : (Bfun (eB idx).1 (pq, rsw₀)) ^ 2 < (Afun (eB idx).1 (pq, rsw₀)) ^ 2 := by
          have := hG0 (Fin.cast (by simp [qG', h0]) (Fin.last (qG (eB idx).1)))
          simp only [G', dite_eq_right h0, ite_eq_left h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_last] at this
          dsimp only [rsw₀]; linarith
        obtain ⟨hQ0, hQ1, hv0, hv1⟩ := hbase hF₀ hG₀
        have hnotle :
            ¬(|f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx))))| ≤
              |g (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx))))|) := by
          rw [hv0, hv1, abs_div, abs_div, not_le]
          rw [div_lt_div_iff₀ (abs_pos.mpr hQ1) (abs_pos.mpr hQ0)]
          rw [← abs_mul, ← abs_mul]
          exact sq_lt_sq.mp hgt
        simp [P', Q', h1, hnotle]
      · have h01 : ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) := by tauto
        have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw₀) = 0 := fun u ↦ by
          have := hF0 (Fin.cast (by simp [pF', h1]) u.castSucc)
          simp only [F', dite_eq_right h1, dite_eq_right h0, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_castSucc] at this
          exact this
        have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw₀) := fun v ↦ by
          have := hG0 (Fin.cast (by simp [qG', h0]) v.castSucc)
          by_cases h2 : (eB idx).2 = 2
          · simp only [G', dite_eq_right h0, ite_eq_right h1, ite_eq_left h2, Fin.cast_cast,
              Fin.cast_eq_self, Fin.snoc_castSucc] at this
            exact this
          · simp only [G', dite_eq_right h0, ite_eq_right h1, ite_eq_right h2, Fin.cast_cast,
              Fin.cast_eq_self, Fin.snoc_castSucc] at this
            exact this
        have hBne : Bfun (eB idx).1 (pq, rsw₀) ≠ 0 := by
          have := hG0 (Fin.cast (by simp [qG', h0]) (Fin.last (qG (eB idx).1)))
          by_cases h2 : (eB idx).2 = 2
          · simp only [G', dite_eq_right h0, ite_eq_right h1, ite_eq_left h2, Fin.cast_cast,
              Fin.cast_eq_self, Fin.snoc_last] at this
            exact ne_of_gt this
          · simp only [G', dite_eq_right h0, ite_eq_right h1, ite_eq_right h2, Fin.cast_cast,
              Fin.cast_eq_self, Fin.snoc_last] at this
            dsimp only [rsw₀]; linarith
        have hBv : Bfun (eB idx).1 (pq, rsw₀) * rsw (lastIdx idx h01) =
            Afun (eB idx).1 (pq, rsw₀) := by
          have := hF0 (Fin.cast (by simp [pF', h1]) (Fin.last (pF (eB idx).1)))
          simp only [F', dite_eq_right h1, dite_eq_right h0, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_last] at this
          dsimp only [rsw₀]; linarith
        obtain ⟨hQ0, hQ1, hv0, hv1⟩ := hbase hF₀ hG₀
        have hv_eq : rsw (lastIdx idx h01) =
            Afun (eB idx).1 (pq, rsw₀) / Bfun (eB idx).1 (pq, rsw₀) :=
          eq_div_of_mul_eq hBne (by linarith)
        have hv_le1 : |rsw (lastIdx idx h01)| ≤ 1 :=
          abs_le.mpr ((Real.mem_unitCube_iff.mp hrsw) _)
        have hP1ne : P (eB idx).1 1 (pq, rsw₀) ≠ 0 := (mul_ne_zero_iff.mp hBne).1
        have hgne :
            g (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx)))) ≠ 0 := by
          rw [hv1]; exact div_ne_zero hP1ne hQ1
        have hdiv_eq :
            f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx)))) /
            g (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx)))) =
            Afun (eB idx).1 (pq, rsw₀) / Bfun (eB idx).1 (pq, rsw₀) := by
          rw [hv0, hv1]; dsimp only [Afun, Bfun]; field_simp [hQ0, hQ1, hP1ne]
        have hle : |f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx))))| ≤
            |g (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx))))| := by
          rw [← div_le_one (abs_pos.mpr hgne), ← abs_div, hdiv_eq, ← hv_eq]
          exact hv_le1
        simp only [P', Q', dite_eq_right h01, div_one]
        change Real.wResDivFun ![f _, g _] = _
        rw [Real.restrictedDivFun_of_le_ne (by simpa using hle) (by simpa using hgne)]
        simpa [hdiv_eq] using hv_eq.symm
  · intro pq rs hpq hrs hq hs
    obtain ⟨b, w, hw, hF0, hG0⟩ := hcomp pq rs hpq hrs hq hs
    by_cases hB0 : Bfun b (pq, Fin.append rs w) = 0
    · let idx := eB.symm (b, 0)
      have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 0))
      have h0 : (eB idx).2 = 0 := congrArg Prod.snd (eB.apply_symm_apply (b, 0))
      clear_value idx; subst hb
      have h1 : (eB idx).2 ≠ 1 := by simp [h0]
      let w' : Fin (K' idx) → ℝ := w ∘ Fin.cast (by simp [K', h0])
      have hπeq : Fin.append rs w' ∘ π idx = Fin.append rs w := by
        ext j; refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j <;> simp [π, w', h0]
      refine ⟨idx, w',
        Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hw) _, ?_, ?_⟩
      · intro u
        simp only [F', dite_eq_right h1, dite_eq_left h0, hπeq]
        exact fin_snoc_apply_prop (P := (· = 0)) hF0 hB0 _
      · intro v; simp [G', dite_eq_left h0, hπeq, hG0]
    · by_cases hgt : (Bfun b (pq, Fin.append rs w)) ^ 2 < (Afun b (pq, Fin.append rs w)) ^ 2
      · let idx := eB.symm (b, 1)
        have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 1))
        have h1 : (eB idx).2 = 1 := congrArg Prod.snd (eB.apply_symm_apply (b, 1))
        clear_value idx; subst hb
        have h0 : (eB idx).2 ≠ 0 := by simp [h1]
        let w' : Fin (K' idx) → ℝ := w ∘ Fin.cast (by simp [K', h1])
        have hπeq : Fin.append rs w' ∘ π idx = Fin.append rs w := by
          ext j; refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j <;> simp [π, w', h1]
        refine ⟨idx, w',
          Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hw) _, ?_, ?_⟩
        · intro u; simp [F', dite_eq_left h1, hπeq, hF0]
        · intro v
          simp only [G', dite_eq_right h0, ite_eq_left h1, hπeq]
          exact fin_snoc_apply_prop (P := (0 < ·)) hG0 (sub_pos.mpr hgt) _
      · have hle : |Afun b (pq, Fin.append rs w) / Bfun b (pq, Fin.append rs w)| ≤ 1 := by
          rw [abs_div, div_le_one (abs_pos.mpr hB0)]
          exact sq_le_sq.mp (not_lt.mp hgt)
        let vval : ℝ := Afun b (pq, Fin.append rs w) / Bfun b (pq, Fin.append rs w)
        have hvval : -1 ≤ vval ∧ vval ≤ 1 := abs_le.mp hle
        rcases lt_or_gt_of_ne hB0 with hBneg | hBpos
        · let idx := eB.symm (b, 3)
          have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 3))
          have h3 : (eB idx).2 = 3 := congrArg Prod.snd (eB.apply_symm_apply (b, 3))
          clear_value idx; subst hb
          have h0 : (eB idx).2 ≠ 0 := by simp [h3]
          have h1 : (eB idx).2 ≠ 1 := by simp [h3]
          have h2 : (eB idx).2 ≠ 2 := by simp [h3]
          have h01 : ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) := by tauto
          let w' : Fin (K' idx) → ℝ :=
            Fin.snoc (α := fun _ ↦ ℝ) w vval ∘ Fin.cast (by simp [K', h01])
          have hπeq : Fin.append rs w' ∘ π idx = Fin.append rs w := by
            ext j
            refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j
            · simpa using congrFun (hπ_rs idx (Fin.append rs w')) a
            · have hcast : π idx (Fin.natAdd (m + m) c) =
                  Fin.natAdd (m + m) (Fin.cast (by simp [K', h01]) c.castSucc) := by
                ext; simp [π, dite_eq_right h01]
              change Fin.append rs w' (π idx (Fin.natAdd (m + m) c)) = _
              rw [hcast, Fin.append_right, Fin.append_right]; simp [w']
          have hlast : Fin.append rs w' (lastIdx idx h01) = vval := by
            have hcast : lastIdx idx h01 =
                Fin.natAdd (m + m) (Fin.cast (by simp [K', h01]) (Fin.last (K (eB idx).1))) := by
              ext; simp [lastIdx]
            rw [hcast, Fin.append_right]; simp [w']
          refine ⟨idx, w', Real.mem_unitCube_iff.mpr fun j ↦ ?_, ?_, ?_⟩
          · exact fin_snoc_apply_prop (P := fun x ↦ -1 ≤ x ∧ x ≤ 1)
              (Real.mem_unitCube_iff.mp hw) hvval _
          · intro u
            simp only [F', dite_eq_right h1, dite_eq_right h0, hπeq, hlast]
            refine fin_snoc_apply_prop (P := (· = 0)) hF0 ?_ _
            dsimp only [vval]; rw [mul_div_cancel₀ _ hB0, sub_self]
          · intro v
            simp only [G', dite_eq_right h0, ite_eq_right h1, ite_eq_right h2, hπeq]
            exact fin_snoc_apply_prop (P := (0 < ·)) hG0 (neg_pos.mpr hBneg) _
        · let idx := eB.symm (b, 2)
          have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 2))
          have h2 : (eB idx).2 = 2 := congrArg Prod.snd (eB.apply_symm_apply (b, 2))
          clear_value idx; subst hb
          have h0 : (eB idx).2 ≠ 0 := by simp [h2]
          have h1 : (eB idx).2 ≠ 1 := by simp [h2]
          have h01 : ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) := by tauto
          let w' : Fin (K' idx) → ℝ :=
            Fin.snoc (α := fun _ ↦ ℝ) w vval ∘ Fin.cast (by simp [K', h01])
          have hπeq : Fin.append rs w' ∘ π idx = Fin.append rs w := by
            ext j
            refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j
            · simpa using congrFun (hπ_rs idx (Fin.append rs w')) a
            · have hcast : π idx (Fin.natAdd (m + m) c) =
                  Fin.natAdd (m + m) (Fin.cast (by simp [K', h01]) c.castSucc) := by
                ext; simp [π, dite_eq_right h01]
              change Fin.append rs w' (π idx (Fin.natAdd (m + m) c)) = _
              rw [hcast, Fin.append_right, Fin.append_right]; simp [w']
          have hlast : Fin.append rs w' (lastIdx idx h01) = vval := by
            have hcast : lastIdx idx h01 =
                Fin.natAdd (m + m) (Fin.cast (by simp [K', h01]) (Fin.last (K (eB idx).1))) := by
              ext; simp [lastIdx]
            rw [hcast, Fin.append_right]; simp [w']
          refine ⟨idx, w', Real.mem_unitCube_iff.mpr fun j ↦ ?_, ?_, ?_⟩
          · exact fin_snoc_apply_prop (P := fun x ↦ -1 ≤ x ∧ x ≤ 1)
              (Real.mem_unitCube_iff.mp hw) hvval _
          · intro u
            simp only [F', dite_eq_right h1, dite_eq_right h0, hπeq, hlast]
            refine fin_snoc_apply_prop (P := (· = 0)) hF0 ?_ _
            dsimp only [vval]; rw [mul_div_cancel₀ _ hB0, sub_self]
          · intro v
            simp only [G', dite_eq_right h0, ite_eq_right h1, ite_eq_left h2, hπeq]
            exact fin_snoc_apply_prop (P := (0 < ·)) hG0 hBpos _

/-- Projective unnesting of `Real.wInvFun` on a represented function. -/
lemma projRep_inv {n m : ℕ} {f : (Fin (n + m) → ℝ) → ℝ} (hf : ProjRep f) :
    ProjRep (fun x ↦ Real.wInvFun ![f x]) := by
  rcases hf with ⟨B, K, pF, qG, F, G, P, Q, hF, hG, hP, hQ, hsound, hcomp⟩
  let eB : Fin (B * 3) ≃ Fin B × Fin 3 := finProdFinEquiv.symm
  let K' : Fin (B * 3) → ℕ := fun idx ↦ K (eB idx).1
  let pF' : Fin (B * 3) → ℕ := fun idx ↦
    if (eB idx).2 = 0 then pF (eB idx).1 + 1 else pF (eB idx).1
  let qG' : Fin (B * 3) → ℕ := fun idx ↦
    if (eB idx).2 = 0 then qG (eB idx).1 else qG (eB idx).1 + 1
  let F' : ∀ idx, Fin (pF' idx) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx u pt ↦
    if h : (eB idx).2 = 0 then
      (Fin.snoc (α := fun _ ↦ ℝ) (fun u₀ ↦ F (eB idx).1 u₀ pt) (P (eB idx).1 0 pt))
        (Fin.cast (by simp [pF', h]) u)
    else F (eB idx).1 (Fin.cast (by simp [pF', h]) u) pt
  let G' : ∀ idx, Fin (qG' idx) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx v pt ↦
    if h : (eB idx).2 = 0 then
      G (eB idx).1 (Fin.cast (by simp [qG', h]) v) pt
    else if (eB idx).2 = 1 then
      (Fin.snoc (α := fun _ ↦ ℝ) (fun v₀ ↦ G (eB idx).1 v₀ pt) (P (eB idx).1 0 pt))
        (Fin.cast (by simp [qG', h]) v)
    else
      (Fin.snoc (α := fun _ ↦ ℝ) (fun v₀ ↦ G (eB idx).1 v₀ pt) (-P (eB idx).1 0 pt))
        (Fin.cast (by simp [qG', h]) v)
  let P' : ∀ idx, Fin 1 →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx _ pt ↦
    if (eB idx).2 = 0 then 0 else Q (eB idx).1 0 pt
  let Q' : ∀ idx, Fin 1 →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx _ pt ↦
    if (eB idx).2 = 0 then 1 else P (eB idx).1 0 pt
  refine ⟨B * 3, K', pF', qG', F', G', P', Q', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx u pt hpt
    by_cases h : (eB idx).2 = 0
    · simp only [F', dite_eq_left h]
      exact analyticAt_fin_snoc (fun u₀ ↦ hF (eB idx).1 u₀ pt hpt) (hP (eB idx).1 0 pt hpt) _
    · simp only [F', dite_eq_right h]; exact hF (eB idx).1 _ pt hpt
  · intro idx v pt hpt
    by_cases h : (eB idx).2 = 0
    · simp only [G', dite_eq_left h]; exact hG (eB idx).1 _ pt hpt
    · by_cases h1 : (eB idx).2 = 1
      · simp only [G', dite_eq_right h, ite_eq_left h1]
        exact analyticAt_fin_snoc (fun v₀ ↦ hG (eB idx).1 v₀ pt hpt) (hP (eB idx).1 0 pt hpt) _
      · simp only [G', dite_eq_right h, ite_eq_right h1]
        exact analyticAt_fin_snoc (fun v₀ ↦ hG (eB idx).1 v₀ pt hpt) (hP (eB idx).1 0 pt hpt).neg _
  · intro idx _ pt hpt
    by_cases h : (eB idx).2 = 0
    · simpa [P', h] using analyticAt_const
    · simpa [P', h] using hQ (eB idx).1 0 pt hpt
  · intro idx _ pt hpt
    by_cases h : (eB idx).2 = 0
    · simpa [Q', h] using analyticAt_const
    · simpa [Q', h] using hP (eB idx).1 0 pt hpt
  · intro idx pq rsw hpq hrsw hq hs hF0 hG0 i
    fin_cases i
    dsimp only [K'] at rsw hrsw hs ⊢
    by_cases h0 : (eB idx).2 = 0
    · have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw) = 0 := fun u ↦ by
        have := hF0 (Fin.cast (by simp [pF', h0]) u.castSucc)
        simp only [F', dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self, Fin.snoc_castSucc] at this
        exact this
      have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw) := fun v ↦ by
        have := hG0 (Fin.cast (by simp [qG', h0]) v)
        simp only [G', dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self] at this
        exact this
      have hP0 : P (eB idx).1 0 (pq, rsw) = 0 := by
        have := hF0 (Fin.cast (by simp [pF', h0]) (Fin.last (pF (eB idx).1)))
        simp only [F', dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self, Fin.snoc_last] at this
        exact this
      obtain ⟨_, hv⟩ := hsound (eB idx).1 pq rsw hpq hrsw hq hs hF₀ hG₀ 0
      have hf0 : f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K (eB idx).1)))) =
          0 := by simpa [hP0] using hv
      refine ⟨by simp [Q', h0], ?_⟩
      simp [P', Q', h0, hf0]
    · have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw) = 0 := fun u ↦ by
        have := hF0 (Fin.cast (by simp [pF', h0]) u)
        simp only [F', dite_eq_right h0, Fin.cast_cast, Fin.cast_eq_self] at this
        exact this
      have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw) := fun v ↦ by
        have := hG0 (Fin.cast (by simp [qG', h0]) v.castSucc)
        by_cases h1 : (eB idx).2 = 1
        · simp only [G', dite_eq_right h0, ite_eq_left h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_castSucc] at this
          exact this
        · simp only [G', dite_eq_right h0, ite_eq_right h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_castSucc] at this
          exact this
      have hPne : P (eB idx).1 0 (pq, rsw) ≠ 0 := by
        have := hG0 (Fin.cast (by simp [qG', h0]) (Fin.last (qG (eB idx).1)))
        by_cases h1 : (eB idx).2 = 1
        · simp only [G', dite_eq_right h0, ite_eq_left h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_last] at this
          exact ne_of_gt this
        · simp only [G', dite_eq_right h0, ite_eq_right h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_last] at this
          linarith
      obtain ⟨hQne, hv⟩ := hsound (eB idx).1 pq rsw hpq hrsw hq hs hF₀ hG₀ 0
      have hfv : f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K (eB idx).1)))) =
          P (eB idx).1 0 (pq, rsw) / Q (eB idx).1 0 (pq, rsw) := hv
      refine ⟨by simpa [Q', h0] using hPne, ?_⟩
      simp only [P', Q', ite_eq_right h0]
      change Real.wInvFun ![f _] = _
      rw [Real.invUnaryFun_of_ne_zero (by simpa [hfv] using div_ne_zero hPne hQne)]
      simp [hfv]
  · intro pq rs hpq hrs hq hs
    obtain ⟨b, w, hw, hF0, hG0⟩ := hcomp pq rs hpq hrs hq hs
    rcases lt_trichotomy (P b 0 (pq, Fin.append rs w)) 0 with hneg | hzero | hpos
    · let idx := eB.symm (b, 2)
      have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 2))
      have h2 : (eB idx).2 = 2 := congrArg Prod.snd (eB.apply_symm_apply (b, 2))
      clear_value idx; subst hb
      have h0 : (eB idx).2 ≠ 0 := by simp [h2]
      have h1 : (eB idx).2 ≠ 1 := by simp [h2]
      refine ⟨idx, w, hw, ?_, ?_⟩
      · intro u; simp [F', dite_eq_right h0, hF0]
      · intro v
        simp only [G', dite_eq_right h0, ite_eq_right h1]
        exact fin_snoc_apply_prop (P := (0 < ·)) hG0 (neg_pos.mpr hneg) _
    · let idx := eB.symm (b, 0)
      have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 0))
      have h0 : (eB idx).2 = 0 := congrArg Prod.snd (eB.apply_symm_apply (b, 0))
      clear_value idx; subst hb
      refine ⟨idx, w, hw, ?_, ?_⟩
      · intro u
        simp only [F', dite_eq_left h0]
        exact fin_snoc_apply_prop (P := (· = 0)) hF0 hzero _
      · intro v; simp [G', dite_eq_left h0, hG0]
    · let idx := eB.symm (b, 1)
      have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 1))
      have h1 : (eB idx).2 = 1 := congrArg Prod.snd (eB.apply_symm_apply (b, 1))
      clear_value idx; subst hb
      have h0 : (eB idx).2 ≠ 0 := by simp [h1]
      refine ⟨idx, w, hw, ?_, ?_⟩
      · intro u; simp [F', dite_eq_right h0, hF0]
      · intro v
        simp only [G', dite_eq_right h0, ite_eq_left h1]
        exact fin_snoc_apply_prop (P := (0 < ·)) hG0 hpos _

end FirstOrder.Language
