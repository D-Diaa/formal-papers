module

public import PaperLib.AlgebraicGeometry.FlagVariety.SemiInfiniteFlag.BraidSubcases

/-!
# Type $A_2$ Yang–Baxter Transformation: Case 4 / Case 6 Same-Path Cancellation

Window patching constructors, surviving vs canceling predicates, and the same-path sign-reversing
involution pairing canceling Case 4 and Case 6 subcases (`4.1↔6.1`, `4.2↔6.2`, `4.5↔6.5`,
`4.6↔6.6`) for the type $A_2$ Yang–Baxter transformation
`pre ++ [α, α+β, β] ++ suf ↦ pre ++ [β, α+β, α] ++ suf`.

## Main declarations

* Window patching constructors & round-trips: `ybPatchWs3`, `ybPatchBb3`, `mkThreeStepWalk`,
  `mkCase4ActiveWalk`, `mkCase4InactiveWalk`
* Surviving and canceling predicates: `IsYBCase46Surviving`, `IsYBCase46Cancel`,
  `isYBCase4_or_threeStep_iff_surviving_or_cancel`, `not_isYBCase46Surviving_and_cancel`
* Same-path sign-reversing involution: `ybCase46CancelInv`, `ybCase46CancelInv_involutive`,
  `ybCase46CancelInv_ne`, `ybCase46CancelInv_oppInv`
-/

public section

namespace RootPairing.SemiInfiniteFlag

open PaperLib.SemiInfiniteFlag
open PaperLib.RootPairing.SemiInfiniteFlag
open RootPairing.weylGroup (ofIdx)
open TauCeti

/-! ### Local 3-step window patching API and round-trip identities -/

section PatchConstructors

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
/-- Root indexing inside the 3-step window `pre ++ [r₀, r₁, r₂] ++ suf`. -/
lemma ybWindow_get (pre suf : List ι) (r₀ r₁ r₂ : ι) :
    (pre ++ [r₀, r₁, r₂] ++ suf)[pre.length]'(by simp) = r₀ ∧
    (pre ++ [r₀, r₁, r₂] ++ suf)[pre.length + 1]'(by simp) = r₁ ∧
    (pre ++ [r₀, r₁, r₂] ++ suf)[pre.length + 2]'(by simp) = r₂ :=
  ⟨by rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]; simp,
   by rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]; simp,
   by rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]; simp⟩

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
/-- `rootSign` equality from a positivity equivalence. -/
lemma rootSign_eq_of_iff {r₁ r₂ : ι} (h : b.IsPos r₁ ↔ b.IsPos r₂) :
    rootSign P b r₁ = rootSign P b r₂ := by
  by_cases h1 : b.IsPos r₁
  · rw [rootSign_of_isPos P b h1, rootSign_of_isPos P b (h.mp h1)]
  · rw [rootSign_of_isNeg P b h1, rootSign_of_isNeg P b (mt h.mpr h1)]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
/-- Negated `rootSign` equality from opposite positivity. -/
lemma rootSign_eq_neg_of_iff_not {r₁ r₂ : ι} (h : b.IsPos r₁ ↔ ¬ b.IsPos r₂) :
    rootSign P b r₁ = -rootSign P b r₂ := by
  by_cases h2 : b.IsPos r₂
  · rw [rootSign_of_isPos P b h2, rootSign_of_isNeg P b (fun h1 ↦ h.mp h1 h2)]
  · rw [rootSign_of_isNeg P b h2, rootSign_of_isPos P b (h.mpr h2)]; ring

omit [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma perm_apply_inv_eq {u : P.weylGroup} {r : ι} :
    P.weylGroupToPerm u (P.weylGroupToPerm u⁻¹ r) = r := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.coe_one, id_eq]

/-- A Bruhat edge is never a quantum edge. -/
lemma ybNot_isQuantumEdge_of_isBruhatEdge {x : P.weylGroup} {r : ι}
    (h : IsBruhatEdge P b x r) : ¬ IsQuantumEdge P b x r := fun hq ↦ by
  have h1 := h.length_eq; have h2 := hq.length_lt; omega

/-- Every Bruhat edge is a QBG edge. -/
lemma qbgEdge_of_bruhat {x : P.weylGroup} {r : ι} (h : IsBruhatEdge P b x r) :
    QBGEdge P b x r := (qbgEdge_iff P b x r).mpr (Or.inl h)

/-- Every quantum edge is a QBG edge. -/
lemma qbgEdge_of_quantum {x : P.weylGroup} {r : ι} (h : IsQuantumEdge P b x r) :
    QBGEdge P b x r := (qbgEdge_iff P b x r).mpr (Or.inr h)

private lemma isYBThreeStep_bb_false {Γ : List ι} {w : P.weylGroup} {s : ℕ}
    {hs : s + 3 ≤ Γ.length} {d : DecoratedWalk P b Γ w} (h3 : IsWindowAllMove P b s hs d) :
    d.1.2 ⟨s, by omega⟩ = false ∧ d.1.2 ⟨s + 1, by omega⟩ = false ∧
    d.1.2 ⟨s + 2, by omega⟩ = false := by
  have h3' := (isWindowAllMove_iff P b s hs d).mp h3
  have hbb := ((isDecoratedWalk_iff P b Γ w d.1.1 d.1.2).mp d.2).2
  refine ⟨hbb ⟨s, by omega⟩ ?_, hbb ⟨s + 1, by omega⟩ ?_, hbb ⟨s + 2, by omega⟩ ?_⟩ <;>
    rw [mem_staySimpleSet] <;> simp only [Fin.castSucc_mk, Fin.succ_mk, not_and]
  · exact fun h _ ↦ h3'.1 h
  · exact fun h _ ↦ h3'.2.1 h
  · exact fun h _ ↦ h3'.2.2 h

private lemma isYBCase4_bb_mid_false {Γ : List ι} {w : P.weylGroup} {s : ℕ}
    {hs : s + 3 ≤ Γ.length} {d : DecoratedWalk P b Γ w} (h4 : IsWindowMiddleMove P b s hs d) :
    d.1.2 ⟨s + 1, by omega⟩ = false := by
  have h4' := (isWindowMiddleMove_iff P b s hs d).mp h4
  have hbb := ((isDecoratedWalk_iff P b Γ w d.1.1 d.1.2).mp d.2).2
  refine hbb ⟨s + 1, by omega⟩ ?_
  rw [mem_staySimpleSet]; simp only [Fin.castSucc_mk, Fin.succ_mk, not_and]
  exact fun h _ ↦ h4'.2.1 (h.trans h4'.1)

/-- Endpoints and middle QBG edge for a Case 4 walk on `pre ++ [α, γ, β] ++ suf`. -/
lemma case4_mid_endpoints {pre suf : List ι} {α β γ : ι} {w : P.weylGroup}
    {d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w}
    (h4 : IsWindowMiddleMove P b pre.length (by simp) d) :
    d.1.1 ⟨pre.length + 3, by simp⟩ = ofIdx P γ * d.1.1 ⟨pre.length, by simp⟩ ∧
    QBGEdge P b (d.1.1 ⟨pre.length, by simp⟩)
      (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ γ)) := by
  have h4' := (isWindowMiddleMove_iff P b pre.length (by simp) d).mp h4
  obtain ⟨hw2, hq, hbr⟩ := isYBCase4_mid_downStep_iff P b (by simp) h4
  obtain ⟨_, g1, _⟩ := ybWindow_get pre suf α γ β
  rw [g1] at hw2 hq hbr
  refine ⟨h4'.2.2.trans hw2, ?_⟩
  by_cases hm : (⟨pre.length + 1, by simp⟩ : Fin _) ∈ downStepSet P b _ d.1.1
  · exact qbgEdge_of_quantum P b (hq.mp hm)
  · exact qbgEdge_of_bruhat P b (hbr.mp hm)

/-- Local QBG edge and simple-root data for an active Case 4 walk. -/
lemma case4_qbg_data (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hγ : γ = P.reflectionPerm α β) {w : P.weylGroup}
    {d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w}
    (hact : IsYBCase4Active P b pre.length (by simp) d) :
    let u := d.1.1 ⟨pre.length, by simp⟩
    let a := P.weylGroupToPerm u⁻¹ α; let c := P.weylGroupToPerm u⁻¹ β
    P.pairingIn ℤ a c = -1 ∧
    P.weylGroupToPerm u⁻¹ γ = P.reflectionPerm a c ∧
    posRootAbs P b a ∈ b.support ∧
    ((⟨pre.length + 1, by simp⟩ : Fin _) ∈ downStepSet P b _ d.1.1 ↔
      IsQuantumEdge P b u (posRootAbs P b (P.reflectionPerm a c))) ∧
    ((⟨pre.length + 1, by simp⟩ : Fin _) ∉ downStepSet P b _ d.1.1 ↔
      IsBruhatEdge P b u (posRootAbs P b (P.reflectionPerm a c))) := by
  subst hγ; dsimp only
  obtain ⟨hab, hc, _⟩ := a2_local_roots P hcomm hαβ (d.1.1 ⟨pre.length, by simp⟩)
  obtain ⟨_, g1, _⟩ := ybWindow_get pre suf α (P.reflectionPerm α β) β
  have h4 := ((isYBCase4Active_iff P b pre.length (by simp) d).mp hact).1
  obtain ⟨_, hq, hbr⟩ := isYBCase4_mid_downStep_iff P b (by simp) h4
  rw [g1, hc] at hq hbr
  exact ⟨hab, hc, (isYBCase4Active_stay_dichotomy P b hcomm hαβ rfl hact).1, hq, hbr⟩

/-- Replace entries `s + 1` and `s + 2` of a walk sequence `ws`. -/
def ybPatchWs3 {m n : ℕ} (s : ℕ) (hmn : m = n) (ws : Fin (n + 1) → P.weylGroup)
    (u₁ u₂ : P.weylGroup) : Fin (m + 1) → P.weylGroup := fun i ↦
  if i.1 = s + 1 then u₁ else if i.1 = s + 2 then u₂ else ws ⟨i.1, by omega⟩

/-- Replace entries `s`, `s + 1`, and `s + 2` of a decoration map `bb`. -/
def ybPatchBb3 {m n : ℕ} (s : ℕ) (hmn : m = n) (bb : Fin n → Bool)
    (d₀ d₁ d₂ : Bool) : Fin m → Bool := fun t ↦
  if t.1 = s then d₀ else if t.1 = s + 1 then d₁ else if t.1 = s + 2 then d₂ else bb ⟨t.1, by omega⟩

omit [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma ybPatchWs3_eval {m n : ℕ} (s : ℕ) (hs3 : s + 3 ≤ n) (hmn : m = n)
    (ws : Fin (n + 1) → P.weylGroup) (u₁ u₂ : P.weylGroup) :
    ybPatchWs3 P s hmn ws u₁ u₂ ⟨s, by omega⟩ = ws ⟨s, by omega⟩ ∧
    ybPatchWs3 P s hmn ws u₁ u₂ ⟨s + 1, by omega⟩ = u₁ ∧
    ybPatchWs3 P s hmn ws u₁ u₂ ⟨s + 2, by omega⟩ = u₂ ∧
    ybPatchWs3 P s hmn ws u₁ u₂ ⟨s + 3, by omega⟩ = ws ⟨s + 3, by omega⟩ ∧
    (∀ i (hi : i < n + 1), (i ≤ s ∨ s + 3 ≤ i) →
      ybPatchWs3 P s hmn ws u₁ u₂ ⟨i, by omega⟩ = ws ⟨i, hi⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [ybPatchWs3]
  · simp only [show s ≠ s + 1 by omega, show s ≠ s + 2 by omega, ↓reduceIte]
  · simp only [↓reduceIte]
  · simp only [show s + 2 ≠ s + 1 by omega, ↓reduceIte]
  · simp only [show s + 3 ≠ s + 1 by omega, show s + 3 ≠ s + 2 by omega, ↓reduceIte]
  · intro i hi hout; simp only [show i ≠ s + 1 by omega, show i ≠ s + 2 by omega, ↓reduceIte]

private lemma ybPatchBb3_eval {m n : ℕ} (s : ℕ) (hs3 : s + 3 ≤ n) (hmn : m = n)
    (bb : Fin n → Bool) (d₀ d₁ d₂ : Bool) :
    ybPatchBb3 s hmn bb d₀ d₁ d₂ ⟨s, by omega⟩ = d₀ ∧
    ybPatchBb3 s hmn bb d₀ d₁ d₂ ⟨s + 1, by omega⟩ = d₁ ∧
    ybPatchBb3 s hmn bb d₀ d₁ d₂ ⟨s + 2, by omega⟩ = d₂ ∧
    (∀ t (ht : t < n), (t < s ∨ s + 3 ≤ t) →
      ybPatchBb3 s hmn bb d₀ d₁ d₂ ⟨t, by omega⟩ = bb ⟨t, ht⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [ybPatchBb3]
  · simp only [↓reduceIte]
  · simp only [show s + 1 ≠ s by omega, ↓reduceIte]
  · simp only [show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega, ↓reduceIte]
  · intro t ht hout
    simp only [show t ≠ s by omega, show t ≠ s + 1 by omega, show t ≠ s + 2 by omega, ↓reduceIte]

private lemma ybPatch_isDecoratedWalk {Γ Ξ : List ι} {s : ℕ} (hlen : Ξ.length = Γ.length)
    (hs3 : s + 3 ≤ Γ.length) {w : P.weylGroup} (d : DecoratedWalk P b Γ w)
    (hroot : ∀ t (ht : t < Γ.length), (t < s ∨ s + 3 ≤ t) → Ξ[t]'(hlen.symm ▸ ht) = Γ[t]'ht)
    {u₁ u₂ : P.weylGroup} {d₀ d₁ d₂ : Bool}
    (hs0 : u₁ = d.1.1 ⟨s, by omega⟩ ∨ (u₁ = ofIdx P (Ξ[s]'(by omega)) * d.1.1 ⟨s, by omega⟩ ∧
      QBGEdge P b (d.1.1 ⟨s, by omega⟩)
        (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Ξ[s]'(by omega))))))
    (hs1 : u₂ = u₁ ∨ (u₂ = ofIdx P (Ξ[s + 1]'(by omega)) * u₁ ∧
      QBGEdge P b u₁ (posRootAbs P b (P.weylGroupToPerm u₁⁻¹ (Ξ[s + 1]'(by omega))))))
    (hs2 : d.1.1 ⟨s + 3, by omega⟩ = u₂ ∨
      (d.1.1 ⟨s + 3, by omega⟩ = ofIdx P (Ξ[s + 2]'(by omega)) * u₂ ∧
        QBGEdge P b u₂ (posRootAbs P b (P.weylGroupToPerm u₂⁻¹ (Ξ[s + 2]'(by omega))))))
    (hb0 : ¬ (u₁ = d.1.1 ⟨s, by omega⟩ ∧
      negRoot P (P.weylGroupToPerm u₁⁻¹ (Ξ[s]'(by omega))) ∈ b.support) → d₀ = false)
    (hb1 : ¬ (u₂ = u₁ ∧
      negRoot P (P.weylGroupToPerm u₂⁻¹ (Ξ[s + 1]'(by omega))) ∈ b.support) → d₁ = false)
    (hb2 : ¬ (d.1.1 ⟨s + 3, by omega⟩ = u₂ ∧
      negRoot P (P.weylGroupToPerm (d.1.1 ⟨s + 3, by omega⟩)⁻¹ (Ξ[s + 2]'(by omega))) ∈
        b.support) → d₂ = false) :
    IsDecoratedWalk P b Ξ w (ybPatchWs3 P s hlen d.1.1 u₁ u₂)
      (ybPatchBb3 s hlen d.1.2 d₀ d₁ d₂) := by
  have hd := (isDecoratedWalk_iff P b Γ w d.1.1 d.1.2).mp d.2
  have hws := (isQuantumWalk_iff P b Γ w d.1.1).mp hd.1
  obtain ⟨hvs0, hvs1, hvs2, hvs3, hvs_out⟩ := ybPatchWs3_eval P s hs3 hlen d.1.1 u₁ u₂
  obtain ⟨hbc0, hbc1, hbc2, hbc_out⟩ := ybPatchBb3_eval s hs3 hlen d.1.2 d₀ d₁ d₂
  have hout : ∀ t : Fin Ξ.length, t.1 ≠ s → t.1 ≠ s + 1 → t.1 ≠ s + 2 →
      ybPatchWs3 P s hlen d.1.1 u₁ u₂ t.castSucc =
        d.1.1 (⟨t.1, by omega⟩ : Fin Γ.length).castSucc ∧
      ybPatchWs3 P s hlen d.1.1 u₁ u₂ t.succ =
        d.1.1 (⟨t.1, by omega⟩ : Fin Γ.length).succ ∧
      Ξ[t] = Γ[(⟨t.1, by omega⟩ : Fin Γ.length)] := fun t h0 h1 h2 ↦
    ⟨hvs_out t.1 (by omega) (by omega), hvs_out (t.1 + 1) (by omega) (by omega),
      hroot t.1 (by omega) (by omega)⟩
  refine (isDecoratedWalk_iff P b Ξ w _ _).mpr ⟨(isQuantumWalk_iff P b Ξ w _).mpr ⟨?_, ?_⟩, ?_⟩
  · exact (hvs_out 0 (by omega) (Or.inl (Nat.zero_le s))).trans hws.1
  · intro t; by_cases ht0 : t.1 = s
    · rw [show t = ⟨s, by omega⟩ from Fin.ext ht0]
      simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs0, hvs1] using hs0
    · by_cases ht1 : t.1 = s + 1
      · rw [show t = ⟨s + 1, by omega⟩ from Fin.ext ht1]
        simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs1, hvs2] using hs1
      · by_cases ht2 : t.1 = s + 2
        · rw [show t = ⟨s + 2, by omega⟩ from Fin.ext ht2]
          simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs2, hvs3] using hs2
        · obtain ⟨hvc, hvs', hrt⟩ := hout t ht0 ht1 ht2
          simpa only [hvc, hvs', hrt] using hws.2 ⟨t.1, by omega⟩
  · intro t ht; by_cases ht0 : t.1 = s
    · rw [show t = ⟨s, by omega⟩ from Fin.ext ht0] at ht ⊢; rw [hbc0]
      exact hb0 fun hm ↦ ht ((mem_staySimpleSet P b).mpr (by
        simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs0, hvs1] using hm))
    · by_cases ht1 : t.1 = s + 1
      · rw [show t = ⟨s + 1, by omega⟩ from Fin.ext ht1] at ht ⊢; rw [hbc1]
        exact hb1 fun hm ↦ ht ((mem_staySimpleSet P b).mpr (by
          simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs1, hvs2] using hm))
      · by_cases ht2 : t.1 = s + 2
        · rw [show t = ⟨s + 2, by omega⟩ from Fin.ext ht2] at ht ⊢; rw [hbc2]
          exact hb2 fun hm ↦ ht ((mem_staySimpleSet P b).mpr (by
            simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hvs2, hvs3] using hm))
        · obtain ⟨hvc, hvs', hrt⟩ := hout t ht0 ht1 ht2
          rw [show t = ⟨t.1, by omega⟩ from Fin.ext rfl, hbc_out t.1 (by omega) (by omega)]
          refine hd.2 ⟨t.1, by omega⟩ fun hmem ↦ ht ((mem_staySimpleSet P b).mpr ?_)
          rw [mem_staySimpleSet] at hmem; simpa only [hvc, hvs', hrt] using hmem

/-- Two decorated walks on equal-length paths agree outside the 3-step window `[s, s+3]`. -/
def YBOutsideAgree {Γ₁ Γ₂ : List ι} {w : P.weylGroup} (s : ℕ) (hlen : Γ₂.length = Γ₁.length)
    (d₁ : DecoratedWalk P b Γ₁ w) (d₂ : DecoratedWalk P b Γ₂ w) : Prop :=
  (∀ i (hi : i < Γ₁.length + 1), (i ≤ s ∨ s + 3 ≤ i) →
    d₂.1.1 ⟨i, by omega⟩ = d₁.1.1 ⟨i, hi⟩) ∧
  (∀ t (ht : t < Γ₁.length), (t < s ∨ s + 3 ≤ t) →
    d₂.1.2 ⟨t, by omega⟩ = d₁.1.2 ⟨t, ht⟩)

@[simp, grind =] lemma ybOutsideAgree_iff {Γ₁ Γ₂ : List ι} {w : P.weylGroup} (s : ℕ)
    (hlen : Γ₂.length = Γ₁.length) (d₁ : DecoratedWalk P b Γ₁ w) (d₂ : DecoratedWalk P b Γ₂ w) :
    YBOutsideAgree P b s hlen d₁ d₂ ↔
      (∀ i (hi : i < Γ₁.length + 1), (i ≤ s ∨ s + 3 ≤ i) →
        d₂.1.1 ⟨i, by omega⟩ = d₁.1.1 ⟨i, hi⟩) ∧
      (∀ t (ht : t < Γ₁.length), (t < s ∨ s + 3 ≤ t) →
        d₂.1.2 ⟨t, by omega⟩ = d₁.1.2 ⟨t, ht⟩) := Iff.rfl

/-- Transitivity of `YBOutsideAgree`. -/
lemma ybOutsideAgree_trans {Γ₁ Γ₂ Γ₃ : List ι} {w : P.weylGroup} {s : ℕ}
    {h12 : Γ₂.length = Γ₁.length} {h23 : Γ₃.length = Γ₂.length}
    {d₁ : DecoratedWalk P b Γ₁ w} {d₂ : DecoratedWalk P b Γ₂ w} {d₃ : DecoratedWalk P b Γ₃ w}
    (ha : YBOutsideAgree P b s h12 d₁ d₂) (hb : YBOutsideAgree P b s h23 d₂ d₃) :
    YBOutsideAgree P b s (h23.trans h12) d₁ d₃ :=
  ⟨fun i hi ho ↦ (hb.1 i (by omega) ho).trans (ha.1 i hi ho),
   fun t ht ho ↦ (hb.2 t (by omega) ho).trans (ha.2 t ht ho)⟩

/-- Two active Case 4 walks agreeing outside `[s, s+3]` are equal. -/
lemma eq_of_isYBCase4Active_outside (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} {d₁ d₂ : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w}
    (h1 : IsYBCase4Active P b pre.length (by simp) d₁)
    (h2 : IsYBCase4Active P b pre.length (by simp) d₂)
    (hout : YBOutsideAgree P b pre.length rfl d₁ d₂) : d₂ = d₁ := by
  have h4₁ := ((isYBCase4Active_iff P b pre.length (by simp) d₁).mp h1).1
  have h4₂ := ((isYBCase4Active_iff P b pre.length (by simp) d₂).mp h2).1
  have h4₁' := (isWindowMiddleMove_iff P b pre.length (by simp) d₁).mp h4₁
  have h4₂' := (isWindowMiddleMove_iff P b pre.length (by simp) d₂).mp h4₂
  have hu : d₂.1.1 ⟨pre.length, by simp⟩ = d₁.1.1 ⟨pre.length, by simp⟩ :=
    hout.1 pre.length (by simp) (Or.inl le_rfl)
  have hu3 : d₂.1.1 ⟨pre.length + 3, by simp⟩ = d₁.1.1 ⟨pre.length + 3, by simp⟩ :=
    hout.1 (pre.length + 3) (by simp) (Or.inr le_rfl)
  obtain ⟨_, hp1, hn1⟩ := isYBCase4Active_stay_dichotomy P b hcomm hαβ hγ h1
  obtain ⟨_, hp2, hn2⟩ := isYBCase4Active_stay_dichotomy P b hcomm hαβ hγ h2
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (funext fun t ↦ ?_))
  · by_cases hi1 : i.1 = pre.length + 1
    · rw [show i = ⟨pre.length + 1, by simp⟩ from Fin.ext hi1, h4₂'.1, hu, h4₁'.1]
    · by_cases hi2 : i.1 = pre.length + 2
      · rw [show i = ⟨pre.length + 2, by simp⟩ from Fin.ext hi2, ← h4₂'.2.2, hu3, h4₁'.2.2]
      · exact hout.1 i.1 i.2 (by omega)
  · by_cases ht0 : t.1 = pre.length
    · rw [show t = ⟨pre.length, by simp⟩ from Fin.ext ht0]
      by_cases ha : b.IsPos (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α)
      · rw [(hp1 ha).1, (hp2 (hu.symm ▸ ha)).1]
      · rw [(hn1 ha).1, (hn2 (hu.symm ▸ ha)).1]
    · by_cases ht1 : t.1 = pre.length + 1
      · rw [show t = ⟨pre.length + 1, by simp⟩ from Fin.ext ht1,
          isYBCase4_bb_mid_false P b h4₂, isYBCase4_bb_mid_false P b h4₁]
      · by_cases ht2 : t.1 = pre.length + 2
        · rw [show t = ⟨pre.length + 2, by simp⟩ from Fin.ext ht2]
          by_cases ha : b.IsPos (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α)
          · rw [(hp1 ha).2.1, (hp2 (hu.symm ▸ ha)).2.1]
          · rw [(hn1 ha).2.1, (hn2 (hu.symm ▸ ha)).2.1]
        · exact hout.2 t.1 t.2 (by omega)

/-- Two 3-step walks agreeing outside `[s, s+3]` are equal. -/
lemma eq_of_isYBThreeStep_outside (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} {d₁ d₂ : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w}
    (h1 : IsWindowAllMove P b pre.length (by simp) d₁)
    (h2 : IsWindowAllMove P b pre.length (by simp) d₂)
    (hout : YBOutsideAgree P b pre.length rfl d₁ d₂) : d₂ = d₁ := by
  obtain ⟨hw1₁, hw2₁, _, _, _, _, _, _, _, _⟩ := isYBThreeStep_edges_iff P b hcomm hαβ hγ h1
  obtain ⟨hw1₂, hw2₂, _, _, _, _, _, _, _, _⟩ := isYBThreeStep_edges_iff P b hcomm hαβ hγ h2
  obtain ⟨hb0₁, hb1₁, hb2₁⟩ := isYBThreeStep_bb_false P b h1
  obtain ⟨hb0₂, hb1₂, hb2₂⟩ := isYBThreeStep_bb_false P b h2
  have hu : d₂.1.1 ⟨pre.length, by simp⟩ = d₁.1.1 ⟨pre.length, by simp⟩ :=
    hout.1 pre.length (by simp) (Or.inl le_rfl)
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (funext fun t ↦ ?_))
  · by_cases hi1 : i.1 = pre.length + 1
    · rw [show i = ⟨pre.length + 1, by simp⟩ from Fin.ext hi1, hw1₂, hu, hw1₁]
    · by_cases hi2 : i.1 = pre.length + 2
      · rw [show i = ⟨pre.length + 2, by simp⟩ from Fin.ext hi2, hw2₂, hu, hw2₁]
      · exact hout.1 i.1 i.2 (by omega)
  · by_cases ht0 : t.1 = pre.length
    · rw [show t = ⟨pre.length, by simp⟩ from Fin.ext ht0, hb0₂, hb0₁]
    · by_cases ht1 : t.1 = pre.length + 1
      · rw [show t = ⟨pre.length + 1, by simp⟩ from Fin.ext ht1, hb1₂, hb1₁]
      · by_cases ht2 : t.1 = pre.length + 2
        · rw [show t = ⟨pre.length + 2, by simp⟩ from Fin.ext ht2, hb2₂, hb2₁]
        · exact hout.2 t.1 t.2 (by omega)

/-- Two Subcase 4.8 (inactive Case 4) walks agreeing outside `[s, s+3]` are equal. -/
lemma eq_of_isYBSubcase48_outside {pre suf : List ι} {α β γ : ι} {w : P.weylGroup}
    {d₁ d₂ : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w}
    (h1 : IsYBSubcase48 P b pre.length (by simp) d₁)
    (h2 : IsYBSubcase48 P b pre.length (by simp) d₂)
    (hout : YBOutsideAgree P b pre.length rfl d₁ d₂) : d₂ = d₁ := by
  obtain ⟨h4₁, hb0₁, hb2₁⟩ := (isYBSubcase48_iff P b pre.length (by simp) d₁).mp h1
  obtain ⟨h4₂, hb0₂, hb2₂⟩ := (isYBSubcase48_iff P b pre.length (by simp) d₂).mp h2
  have h4₁' := (isWindowMiddleMove_iff P b pre.length (by simp) d₁).mp h4₁
  have h4₂' := (isWindowMiddleMove_iff P b pre.length (by simp) d₂).mp h4₂
  have hu : d₂.1.1 ⟨pre.length, by simp⟩ = d₁.1.1 ⟨pre.length, by simp⟩ :=
    hout.1 pre.length (by simp) (Or.inl le_rfl)
  have hu3 : d₂.1.1 ⟨pre.length + 3, by simp⟩ = d₁.1.1 ⟨pre.length + 3, by simp⟩ :=
    hout.1 (pre.length + 3) (by simp) (Or.inr le_rfl)
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (funext fun t ↦ ?_))
  · by_cases hi1 : i.1 = pre.length + 1
    · rw [show i = ⟨pre.length + 1, by simp⟩ from Fin.ext hi1, h4₂'.1, hu, h4₁'.1]
    · by_cases hi2 : i.1 = pre.length + 2
      · rw [show i = ⟨pre.length + 2, by simp⟩ from Fin.ext hi2, ← h4₂'.2.2, hu3, h4₁'.2.2]
      · exact hout.1 i.1 i.2 (by omega)
  · by_cases ht0 : t.1 = pre.length
    · rw [show t = ⟨pre.length, by simp⟩ from Fin.ext ht0, hb0₂, hb0₁]
    · by_cases ht1 : t.1 = pre.length + 1
      · rw [show t = ⟨pre.length + 1, by simp⟩ from Fin.ext ht1,
          isYBCase4_bb_mid_false P b h4₂, isYBCase4_bb_mid_false P b h4₁]
      · by_cases ht2 : t.1 = pre.length + 2
        · rw [show t = ⟨pre.length + 2, by simp⟩ from Fin.ext ht2, hb2₂, hb2₁]
        · exact hout.2 t.1 t.2 (by omega)

/-- Construct a 3-step decorated walk on `pre ++ [δ₁, γ, δ₂] ++ suf` from any walk `d` on `Γ`
with matching outer path and `d.ws (s+3) = s_γ d.ws s`, given the three QBG edges. -/
noncomputable def mkThreeStepWalk (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {Γ : List ι} {pre suf : List ι} {δ₁ δ₂ γ : ι} (hδ : P.pairingIn ℤ δ₁ δ₂ = -1)
    (hγ : γ = P.reflectionPerm δ₁ δ₂) (hlen : (pre ++ [δ₁, γ, δ₂] ++ suf).length = Γ.length)
    (hroot : ∀ t (ht : t < Γ.length), (t < pre.length ∨ pre.length + 3 ≤ t) →
      (pre ++ [δ₁, γ, δ₂] ++ suf)[t]'(hlen.symm ▸ ht) = Γ[t]'ht)
    {w : P.weylGroup} (d : DecoratedWalk P b Γ w)
    (hw3 : d.1.1 ⟨pre.length + 3, by simp [← hlen]⟩ =
      ofIdx P γ * d.1.1 ⟨pre.length, by simp [← hlen]⟩)
    (he0 : QBGEdge P b (d.1.1 ⟨pre.length, by simp [← hlen]⟩)
      (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₁)))
    (he1 : QBGEdge P b
      (d.1.1 ⟨pre.length, by simp [← hlen]⟩ *
        ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₁))
      (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₂)))
    (he2 : QBGEdge P b
      (d.1.1 ⟨pre.length, by simp [← hlen]⟩ *
        ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₁) *
        ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₂))
      (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₁))) :
    DecoratedWalk P b (pre ++ [δ₁, γ, δ₂] ++ suf) w :=
  ⟨(ybPatchWs3 P pre.length hlen d.1.1
      (ofIdx P δ₁ * d.1.1 ⟨pre.length, by simp [← hlen]⟩)
      (ofIdx P γ * (ofIdx P δ₁ * d.1.1 ⟨pre.length, by simp [← hlen]⟩)),
    ybPatchBb3 pre.length hlen d.1.2 false false false),
   by
    subst hγ
    have hs3 : pre.length + 3 ≤ Γ.length := by simp [← hlen]
    set u := d.1.1 ⟨pre.length, by omega⟩
    obtain ⟨g0, g1, g2⟩ := ybWindow_get pre suf δ₁ (P.reflectionPerm δ₁ δ₂) δ₂
    obtain ⟨_, _, _, _, hr1, _, _, hr2, hu2, _, _, hbraid⟩ := a2_local_roots P hcomm hδ u
    refine ybPatch_isDecoratedWalk P b hlen hs3 d hroot
      (Or.inr ⟨by rw [g0], by rw [g0]; exact he0⟩)
      (Or.inr ⟨by rw [g1], by
        rw [g1, hr1, (mul_ofIdx_inv_weylGroupToPerm P u δ₁).symm]; exact he1⟩)
      (Or.inr ⟨by rw [g2, hw3, hbraid], by rw [g2, hr2, hu2]; exact he2⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

/-- Key properties of `mkThreeStepWalk`: 3-step witness and outside agreement. -/
lemma mkThreeStepWalk_props (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {Γ : List ι} {pre suf : List ι} {δ₁ δ₂ γ : ι} (hδ : P.pairingIn ℤ δ₁ δ₂ = -1)
    (hγ : γ = P.reflectionPerm δ₁ δ₂) (hlen : (pre ++ [δ₁, γ, δ₂] ++ suf).length = Γ.length)
    (hroot : ∀ t (ht : t < Γ.length), (t < pre.length ∨ pre.length + 3 ≤ t) →
      (pre ++ [δ₁, γ, δ₂] ++ suf)[t]'(hlen.symm ▸ ht) = Γ[t]'ht)
    {w : P.weylGroup} (d : DecoratedWalk P b Γ w)
    (hw3 : d.1.1 ⟨pre.length + 3, by simp [← hlen]⟩ =
      ofIdx P γ * d.1.1 ⟨pre.length, by simp [← hlen]⟩)
    (he0 : QBGEdge P b (d.1.1 ⟨pre.length, by simp [← hlen]⟩)
      (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₁)))
    (he1 : QBGEdge P b
      (d.1.1 ⟨pre.length, by simp [← hlen]⟩ *
        ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₁))
      (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₂)))
    (he2 : QBGEdge P b
      (d.1.1 ⟨pre.length, by simp [← hlen]⟩ *
        ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₁) *
        ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₂))
      (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ δ₁))) :
    let d' := mkThreeStepWalk P b hcomm hδ hγ hlen hroot d hw3 he0 he1 he2
    IsWindowAllMove P b pre.length (by simp) d' ∧
    d'.1.1 ⟨pre.length, by simp⟩ = d.1.1 ⟨pre.length, by simp [← hlen]⟩ ∧
    YBOutsideAgree P b pre.length hlen d d' := by
  subst hγ; dsimp only [mkThreeStepWalk]
  have hs3 : pre.length + 3 ≤ Γ.length := by simp [← hlen]
  obtain ⟨h0, h1, h2, h3, hout⟩ := ybPatchWs3_eval P pre.length hs3 hlen d.1.1
    (ofIdx P δ₁ * d.1.1 ⟨pre.length, by omega⟩)
    (ofIdx P (P.reflectionPerm δ₁ δ₂) * (ofIdx P δ₁ * d.1.1 ⟨pre.length, by omega⟩))
  obtain ⟨_, _, _, hbout⟩ := ybPatchBb3_eval pre.length hs3 hlen d.1.2 false false false
  have hbraid := (a2_local_roots P hcomm hδ (d.1.1 ⟨pre.length, by omega⟩)).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨(isWindowAllMove_iff P b pre.length (by simp) _).mpr ⟨?_, ?_, ?_⟩, h0, ⟨hout, hbout⟩⟩
  · dsimp only; rw [h1, h0]; exact ne_ofIdx_mul P _
  · dsimp only; rw [h2, h1]; exact ne_ofIdx_mul P _
  · dsimp only; rw [h3, hw3, ← hbraid, h2]; exact ne_ofIdx_mul P _

/-- Construct an active Case 4 decorated walk on `pre ++ [ε₁, γ, ε₂] ++ suf` from any walk `d` on
`Γ` with matching outer path and `d.ws (s+3) = s_γ d.ws s`. -/
noncomputable def mkCase4ActiveWalk (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {Γ : List ι} {pre suf : List ι} {ε₁ ε₂ γ : ι} (hε : P.pairingIn ℤ ε₁ ε₂ = -1)
    (hγ : γ = P.reflectionPerm ε₁ ε₂) (hlen : (pre ++ [ε₁, γ, ε₂] ++ suf).length = Γ.length)
    (hroot : ∀ t (ht : t < Γ.length), (t < pre.length ∨ pre.length + 3 ≤ t) →
      (pre ++ [ε₁, γ, ε₂] ++ suf)[t]'(hlen.symm ▸ ht) = Γ[t]'ht)
    {w : P.weylGroup} (d : DecoratedWalk P b Γ w)
    (hw3 : d.1.1 ⟨pre.length + 3, by simp [← hlen]⟩ =
      ofIdx P γ * d.1.1 ⟨pre.length, by simp [← hlen]⟩)
    (hmid : QBGEdge P b (d.1.1 ⟨pre.length, by simp [← hlen]⟩)
      (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ γ)))
    (hsupp : posRootAbs P b
      (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ ε₁) ∈ b.support) :
    DecoratedWalk P b (pre ++ [ε₁, γ, ε₂] ++ suf) w :=
  ⟨(ybPatchWs3 P pre.length hlen d.1.1 (d.1.1 ⟨pre.length, by simp [← hlen]⟩)
      (ofIdx P γ * d.1.1 ⟨pre.length, by simp [← hlen]⟩),
    ybPatchBb3 pre.length hlen d.1.2
      (@decide (¬ b.IsPos (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ ε₁))
        (Classical.propDecidable _))
      false
      (@decide (b.IsPos (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ ε₁))
        (Classical.propDecidable _))),
   by
    subst hγ
    have hs3 : pre.length + 3 ≤ Γ.length := by simp [← hlen]
    set u := d.1.1 ⟨pre.length, by omega⟩
    obtain ⟨g0, g1, g2⟩ := ybWindow_get pre suf ε₁ (P.reflectionPerm ε₁ ε₂) ε₂
    have hperm2 := (a2_local_roots P hcomm hε u).2.2.2.2.2.2.1
    refine ybPatch_isDecoratedWalk P b hlen hs3 d hroot (Or.inl rfl)
      (Or.inr ⟨by rw [g1], by rw [g1]; exact hmid⟩) (Or.inl hw3) ?_ (fun _ ↦ rfl) ?_
    · intro hns; rw [g0] at hns
      simp only [decide_eq_false_iff_not, not_not]
      by_contra hneg
      exact hns ⟨rfl, by rwa [posRootAbs_of_isNeg P b hneg] at hsupp⟩
    · intro hns; rw [g2, hw3, hperm2, negRoot_negRoot] at hns
      simp only [decide_eq_false_iff_not]
      intro hpos
      exact hns ⟨rfl, by rwa [posRootAbs_of_isPos P b hpos] at hsupp⟩⟩

/-- Key properties of `mkCase4ActiveWalk`: active Case 4 witness and outside agreement. -/
lemma mkCase4ActiveWalk_props (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {Γ : List ι} {pre suf : List ι} {ε₁ ε₂ γ : ι} (hε : P.pairingIn ℤ ε₁ ε₂ = -1)
    (hγ : γ = P.reflectionPerm ε₁ ε₂) (hlen : (pre ++ [ε₁, γ, ε₂] ++ suf).length = Γ.length)
    (hroot : ∀ t (ht : t < Γ.length), (t < pre.length ∨ pre.length + 3 ≤ t) →
      (pre ++ [ε₁, γ, ε₂] ++ suf)[t]'(hlen.symm ▸ ht) = Γ[t]'ht)
    {w : P.weylGroup} (d : DecoratedWalk P b Γ w)
    (hw3 : d.1.1 ⟨pre.length + 3, by simp [← hlen]⟩ =
      ofIdx P γ * d.1.1 ⟨pre.length, by simp [← hlen]⟩)
    (hmid : QBGEdge P b (d.1.1 ⟨pre.length, by simp [← hlen]⟩)
      (posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ γ)))
    (hsupp : posRootAbs P b
      (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp [← hlen]⟩)⁻¹ ε₁) ∈ b.support) :
    let d' := mkCase4ActiveWalk P b hcomm hε hγ hlen hroot d hw3 hmid hsupp
    IsYBCase4Active P b pre.length (by simp) d' ∧
    d'.1.1 ⟨pre.length, by simp⟩ = d.1.1 ⟨pre.length, by simp [← hlen]⟩ ∧
    YBOutsideAgree P b pre.length hlen d d' := by
  subst hγ; dsimp only [mkCase4ActiveWalk]
  have hs3 : pre.length + 3 ≤ Γ.length := by simp [← hlen]
  set u := d.1.1 ⟨pre.length, by omega⟩
  obtain ⟨h0, h1, h2, h3, hout⟩ :=
    ybPatchWs3_eval P pre.length hs3 hlen d.1.1 u (ofIdx P (P.reflectionPerm ε₁ ε₂) * u)
  obtain ⟨hb0, _, hb2, hbout⟩ := ybPatchBb3_eval pre.length hs3 hlen d.1.2
    (@decide (¬ b.IsPos (P.weylGroupToPerm u⁻¹ ε₁)) (Classical.propDecidable _)) false
    (@decide (b.IsPos (P.weylGroupToPerm u⁻¹ ε₁)) (Classical.propDecidable _))
  refine ⟨(isYBCase4Active_iff P b pre.length (by simp) _).mpr
      ⟨(isWindowMiddleMove_iff P b pre.length (by simp) _).mpr
        ⟨h1.trans h0.symm, by dsimp only; rw [h2, h0]; exact ne_ofIdx_mul P u,
          (h3.trans hw3).trans h2.symm⟩, ?_⟩, h0, ⟨hout, hbout⟩⟩
  dsimp only
  rw [hb0, hb2, @decide_eq_true_eq _ (Classical.propDecidable _),
    @decide_eq_true_eq _ (Classical.propDecidable _)]
  exact (Classical.em (b.IsPos (P.weylGroupToPerm u⁻¹ ε₁))).symm

/-- Construct a cross-path inactive Case 4 (Subcase 4.8) walk on `pre ++ [β, γ, α] ++ suf`. -/
noncomputable def mkCase4InactiveWalk
    {pre suf : List ι} {α β γ : ι} {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h48 : IsYBSubcase48 P b pre.length (by simp) d) :
    DecoratedWalk P b (pre ++ [β, γ, α] ++ suf) w :=
  ⟨(ybPatchWs3 P pre.length (by simp) d.1.1 (d.1.1 ⟨pre.length, by simp⟩)
      (ofIdx P γ * d.1.1 ⟨pre.length, by simp⟩),
    ybPatchBb3 pre.length (by simp) d.1.2 false false false),
   by
    have h4 := ((isYBSubcase48_iff P b pre.length (by simp) d).mp h48).1
    exact ybPatch_isDecoratedWalk P b (by simp) (by simp) d
      (fun t ht hout ↦ getElem_pre_mid_suf pre [α, γ, β] [β, γ, α] suf rfl ht hout)
      (Or.inl rfl)
      (Or.inr ⟨by rw [(ybWindow_get pre suf β γ α).2.1],
        by rw [(ybWindow_get pre suf β γ α).2.1]; exact (case4_mid_endpoints P b h4).2⟩)
      (Or.inl (case4_mid_endpoints P b h4).1) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

/-- Key properties of `mkCase4InactiveWalk`: Subcase 4.8 witness and outside agreement. -/
lemma mkCase4InactiveWalk_props
    {pre suf : List ι} {α β γ : ι} {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h48 : IsYBSubcase48 P b pre.length (by simp) d) :
    let d' := mkCase4InactiveWalk P b d h48
    IsYBSubcase48 P b pre.length (by simp) d' ∧
    YBOutsideAgree P b pre.length (by simp) d d' := by
  dsimp only [mkCase4InactiveWalk]
  have hlen : (pre ++ [β, γ, α] ++ suf).length = (pre ++ [α, γ, β] ++ suf).length := by simp
  have h4 := ((isYBSubcase48_iff P b pre.length (by simp) d).mp h48).1
  have hw3 := (case4_mid_endpoints P b h4).1
  obtain ⟨h0, h1, h2, h3, hout⟩ := ybPatchWs3_eval P pre.length (by simp) hlen d.1.1
    (d.1.1 ⟨pre.length, by simp⟩) (ofIdx P γ * d.1.1 ⟨pre.length, by simp⟩)
  obtain ⟨hb0, _, hb2, hbout⟩ := ybPatchBb3_eval pre.length (by simp) hlen d.1.2 false false false
  refine ⟨(isYBSubcase48_iff P b pre.length (by simp) _).mpr
      ⟨(isWindowMiddleMove_iff P b pre.length (by simp) _).mpr
        ⟨h1.trans h0.symm, by dsimp only; rw [h2, h0]; exact ne_ofIdx_mul P _,
          (h3.trans hw3).trans h2.symm⟩, hb0, hb2⟩, ⟨hout, hbout⟩⟩

end PatchConstructors

/-! ### Surviving vs canceling predicates (`IsYBCase46Surviving`, `IsYBCase46Cancel`) -/

section SurvivingCancelPredicates

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- **Surviving Case 4 / Case 6 walks (`S_Γ ∩ (Case 4 ∪ Case 6)`)**: Subcases 4.3, 4.4, 4.7, 4.8,
6.3, 6.4, 6.7, 6.8, 6.9, 6.10, paired bijectively across `Γ` and `Ξ` with `YBSameInv`. -/
def IsYBCase46Surviving {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsYBSubcase43 P b s hs d ∨ IsYBSubcase44 P b s hs d ∨
  IsYBSubcase47 P b s hs d ∨ IsYBSubcase48 P b s hs d ∨
  IsYBSubcase63 P b s hs d ∨ IsYBSubcase64 P b s hs d ∨
  IsYBSubcase67 P b s hs d ∨ IsYBSubcase68 P b s hs d ∨
  IsYBSubcase69 P b s hs d ∨ IsYBSubcase610 P b s hs d

@[simp, grind =] theorem isYBCase46Surviving_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBCase46Surviving P b s hs d ↔
      IsYBSubcase43 P b s hs d ∨ IsYBSubcase44 P b s hs d ∨
      IsYBSubcase47 P b s hs d ∨ IsYBSubcase48 P b s hs d ∨
      IsYBSubcase63 P b s hs d ∨ IsYBSubcase64 P b s hs d ∨
      IsYBSubcase67 P b s hs d ∨ IsYBSubcase68 P b s hs d ∨
      IsYBSubcase69 P b s hs d ∨ IsYBSubcase610 P b s hs d := Iff.rfl

/-- **Canceling Case 4 / Case 6 walks (`(C_Γ \ S_Γ) ∩ (Case 4 ∪ Case 6)`)**: Subcases 4.1, 4.2,
4.5, 4.6, 6.1, 6.2, 6.5, 6.6, paired within `Γ` by a fixed-point-free `YBOppInv` involution. -/
def IsYBCase46Cancel {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsYBSubcase41 P b s hs d ∨ IsYBSubcase42 P b s hs d ∨
  IsYBSubcase45 P b s hs d ∨ IsYBSubcase46 P b s hs d ∨
  IsYBSubcase61 P b s hs d ∨ IsYBSubcase62 P b s hs d ∨
  IsYBSubcase65 P b s hs d ∨ IsYBSubcase66 P b s hs d

@[simp, grind =] theorem isYBCase46Cancel_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBCase46Cancel P b s hs d ↔
      IsYBSubcase41 P b s hs d ∨ IsYBSubcase42 P b s hs d ∨
      IsYBSubcase45 P b s hs d ∨ IsYBSubcase46 P b s hs d ∨
      IsYBSubcase61 P b s hs d ∨ IsYBSubcase62 P b s hs d ∨
      IsYBSubcase65 P b s hs d ∨ IsYBSubcase66 P b s hs d := Iff.rfl

/-- Complete decomposition of `IsWindowMiddleMove ∨ IsWindowAllMove` into surviving and canceling
walks. -/
theorem isYBCase4_or_threeStep_iff_surviving_or_cancel
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {pre suf : List ι} {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w) :
    (IsWindowMiddleMove P b pre.length (by simp) d ∨ IsWindowAllMove P b pre.length (by simp) d) ↔
      (IsYBCase46Surviving P b pre.length (by simp) d ∨
        IsYBCase46Cancel P b pre.length (by simp) d) := by
  rw [isYBCase4_partition P b pre.length (by simp) d,
    isYBThreeStep_partition P b hcomm hαβ hγ d, isYBCase46Surviving_iff, isYBCase46Cancel_iff]
  tauto

/-- Surviving and canceling Case 4 / Case 6 walks are disjoint. -/
theorem not_isYBCase46Surviving_and_cancel
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {pre suf : List ι} {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β) {w : P.weylGroup}
    {d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w}
    (hs : IsYBCase46Surviving P b pre.length (by simp) d)
    (hc : IsYBCase46Cancel P b pre.length (by simp) d) : False := by
  have hd4 := isYBSubcase4_pairwise_disjoint P b hcomm hαβ hγ d
  have hu6 := isYBSubcase6_unique P b pre.length (by simp) d
  have h46 : IsWindowMiddleMove P b pre.length (by simp) d →
      IsWindowAllMove P b pre.length (by simp) d → False :=
    not_isYBCase4_and_isYBThreeStep P b (by simp)
  have hs_split :
      (IsYBSubcase43 P b pre.length (by simp) d ∨ IsYBSubcase44 P b pre.length (by simp) d ∨
        IsYBSubcase47 P b pre.length (by simp) d ∨ IsYBSubcase48 P b pre.length (by simp) d) ∨
      (∃ i : Fin 10, (i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 6 ∨ i.1 = 7 ∨ i.1 = 8 ∨ i.1 = 9) ∧
        ![IsYBSubcase61 P b pre.length (by simp) d, IsYBSubcase62 P b pre.length (by simp) d,
          IsYBSubcase63 P b pre.length (by simp) d, IsYBSubcase64 P b pre.length (by simp) d,
          IsYBSubcase65 P b pre.length (by simp) d, IsYBSubcase66 P b pre.length (by simp) d,
          IsYBSubcase67 P b pre.length (by simp) d, IsYBSubcase68 P b pre.length (by simp) d,
          IsYBSubcase69 P b pre.length (by simp) d,
          IsYBSubcase610 P b pre.length (by simp) d] i) := by
    rcases (isYBCase46Surviving_iff ..).mp hs with
      h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr ⟨(2 : Fin 10), Or.inl rfl, h⟩
    · exact Or.inr ⟨(3 : Fin 10), Or.inr (Or.inl rfl), h⟩
    · exact Or.inr ⟨(6 : Fin 10), Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact Or.inr ⟨(7 : Fin 10), Or.inr (Or.inr (Or.inr (Or.inl rfl))), h⟩
    · exact Or.inr ⟨(8 : Fin 10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h⟩
    · exact Or.inr ⟨(9 : Fin 10), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h⟩
  have hc_split :
      (IsYBSubcase41 P b pre.length (by simp) d ∨ IsYBSubcase42 P b pre.length (by simp) d ∨
        IsYBSubcase45 P b pre.length (by simp) d ∨ IsYBSubcase46 P b pre.length (by simp) d) ∨
      (∃ j : Fin 10, (j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 4 ∨ j.1 = 5) ∧
        ![IsYBSubcase61 P b pre.length (by simp) d, IsYBSubcase62 P b pre.length (by simp) d,
          IsYBSubcase63 P b pre.length (by simp) d, IsYBSubcase64 P b pre.length (by simp) d,
          IsYBSubcase65 P b pre.length (by simp) d, IsYBSubcase66 P b pre.length (by simp) d,
          IsYBSubcase67 P b pre.length (by simp) d, IsYBSubcase68 P b pre.length (by simp) d,
          IsYBSubcase69 P b pre.length (by simp) d,
          IsYBSubcase610 P b pre.length (by simp) d] j) := by
    rcases (isYBCase46Cancel_iff ..).mp hc with h | h | h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr ⟨(0 : Fin 10), Or.inl rfl, h⟩
    · exact Or.inr ⟨(1 : Fin 10), Or.inr (Or.inl rfl), h⟩
    · exact Or.inr ⟨(4 : Fin 10), Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact Or.inr ⟨(5 : Fin 10), Or.inr (Or.inr (Or.inr rfl)), h⟩
  have h4_of_s :
      (IsYBSubcase43 P b pre.length (by simp) d ∨ IsYBSubcase44 P b pre.length (by simp) d ∨
        IsYBSubcase47 P b pre.length (by simp) d ∨ IsYBSubcase48 P b pre.length (by simp) d) →
      IsWindowMiddleMove P b pre.length (by simp) d := by
    rintro (h | h | h | h)
    · exact ((isYBCase4Active_iff ..).mp ((isYBSubcase43_iff ..).mp h).1).1
    · exact ((isYBCase4Active_iff ..).mp ((isYBSubcase44_iff ..).mp h).1).1
    · exact ((isYBCase4Active_iff ..).mp ((isYBSubcase47_iff ..).mp h).1).1
    · exact ((isYBSubcase48_iff ..).mp h).1
  have h4_of_c :
      (IsYBSubcase41 P b pre.length (by simp) d ∨ IsYBSubcase42 P b pre.length (by simp) d ∨
        IsYBSubcase45 P b pre.length (by simp) d ∨ IsYBSubcase46 P b pre.length (by simp) d) →
      IsWindowMiddleMove P b pre.length (by simp) d := by
    rintro (h | h | h | h)
    · exact ((isYBCase4Active_iff ..).mp ((isYBSubcase41_iff ..).mp h).1).1
    · exact ((isYBCase4Active_iff ..).mp ((isYBSubcase42_iff ..).mp h).1).1
    · exact ((isYBCase4Active_iff ..).mp ((isYBSubcase45_iff ..).mp h).1).1
    · exact ((isYBCase4Active_iff ..).mp ((isYBSubcase46_iff ..).mp h).1).1
  have h3_of_p6 : ∀ k : Fin 10,
      ![IsYBSubcase61 P b pre.length (by simp) d, IsYBSubcase62 P b pre.length (by simp) d,
        IsYBSubcase63 P b pre.length (by simp) d, IsYBSubcase64 P b pre.length (by simp) d,
        IsYBSubcase65 P b pre.length (by simp) d, IsYBSubcase66 P b pre.length (by simp) d,
        IsYBSubcase67 P b pre.length (by simp) d, IsYBSubcase68 P b pre.length (by simp) d,
        IsYBSubcase69 P b pre.length (by simp) d, IsYBSubcase610 P b pre.length (by simp) d] k →
      IsWindowAllMove P b pre.length (by simp) d := by
    intro k hk; fin_cases k
    · exact ((isYBSubcase61_iff ..).mp hk).1
    · exact ((isYBSubcase62_iff ..).mp hk).1
    · exact ((isYBSubcase63_iff ..).mp hk).1
    · exact ((isYBSubcase64_iff ..).mp hk).1
    · exact ((isYBSubcase65_iff ..).mp hk).1
    · exact ((isYBSubcase66_iff ..).mp hk).1
    · exact ((isYBSubcase67_iff ..).mp hk).1
    · exact ((isYBSubcase68_iff ..).mp hk).1
    · exact ((isYBSubcase69_iff ..).mp hk).1
    · exact ((isYBSubcase610_iff ..).mp hk).1
  rcases hs_split with hs4 | ⟨i, hi, hpi⟩ <;> rcases hc_split with hc4 | ⟨j, hj, hpj⟩
  · rcases hs4 with h | h | h | h
    · rcases hc4 with c | c | c | c
      · exact hd4.2.1 ⟨c, h⟩
      · exact hd4.2.2.2.1 ⟨c, h⟩
      · exact hd4.2.2.2.2.2.2.2.2.2.1 (Or.inr <| Or.inr <| Or.inl h) (Or.inl c)
      · exact hd4.2.2.2.2.2.2.2.2.2.1 (Or.inr <| Or.inr <| Or.inl h) (Or.inr <| Or.inl c)
    · rcases hc4 with c | c | c | c
      · exact hd4.2.2.1 ⟨c, h⟩
      · exact hd4.2.2.2.2.1 ⟨c, h⟩
      · exact hd4.2.2.2.2.2.2.2.2.2.1 (Or.inr <| Or.inr <| Or.inr h) (Or.inl c)
      · exact hd4.2.2.2.2.2.2.2.2.2.1 (Or.inr <| Or.inr <| Or.inr h) (Or.inr <| Or.inl c)
    · rcases hc4 with c | c | c | c
      · exact hd4.2.2.2.2.2.2.2.2.2.1 (Or.inl c) (Or.inr <| Or.inr h)
      · exact hd4.2.2.2.2.2.2.2.2.2.1 (Or.inr <| Or.inl c) (Or.inr <| Or.inr h)
      · exact hd4.2.2.2.2.2.2.2.1 ⟨c, h⟩
      · exact hd4.2.2.2.2.2.2.2.2.1 ⟨c, h⟩
    · rcases hc4 with c | c | c | c
      · exact hd4.2.2.2.2.2.2.2.2.2.2 ((isYBSubcase41_iff ..).mp c).1 h
      · exact hd4.2.2.2.2.2.2.2.2.2.2 ((isYBSubcase42_iff ..).mp c).1 h
      · exact hd4.2.2.2.2.2.2.2.2.2.2 ((isYBSubcase45_iff ..).mp c).1 h
      · exact hd4.2.2.2.2.2.2.2.2.2.2 ((isYBSubcase46_iff ..).mp c).1 h
  · exact h46 (h4_of_s hs4) (h3_of_p6 j hpj)
  · exact h46 (h4_of_c hc4) (h3_of_p6 i hpi)
  · have hij : i.1 = j.1 := congrArg Fin.val (hu6 i j hpi hpj)
    omega

end SurvivingCancelPredicates

/-! ### Same-path canceling involution (`4.1↔6.1`, `4.2↔6.2`, `4.5↔6.5`, `4.6↔6.6`) -/

section SamePathCancel

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private noncomputable def sub41To61 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase41 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBSubcase61 P b pre.length (by simp) d' ∧ YBOutsideAgree P b pre.length rfl d d' } := by
  obtain ⟨hact, hsgn, hmid⟩ := (isYBSubcase41_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α γ β
  obtain ⟨hab, _, hsupp, hq, _⟩ := case4_qbg_data P b hcomm hαβ hγ hact
  rw [g0, g2] at hsgn
  obtain ⟨hq0, hq1, hq2⟩ := (qbg_qqq_iff P b hcomm hab _).mpr ⟨hsupp, hsgn.symm, hq.mp hmid⟩
  have h4 := ((isYBCase4Active_iff P b pre.length (by simp) d).mp hact).1
  let d' := mkThreeStepWalk P b hcomm hαβ hγ rfl (fun _ _ _ ↦ rfl) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_quantum P b hq0) (qbgEdge_of_quantum P b hq1)
    (qbgEdge_of_quantum P b hq2)
  obtain ⟨h3, hu, hout⟩ := mkThreeStepWalk_props P b hcomm hαβ hγ rfl (fun _ _ _ ↦ rfl) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_quantum P b hq0) (qbgEdge_of_quantum P b hq1)
    (qbgEdge_of_quantum P b hq2)
  obtain ⟨_, _, _, _, eq0, _, eq1, _, eq2, _⟩ := isYBThreeStep_edges_iff P b hcomm hαβ hγ h3
  rw [hu] at eq0 eq1 eq2
  exact ⟨d', (isYBSubcase61_iff P b pre.length (by simp) d').mpr
    ⟨h3, eq0.mpr hq0, eq1.mpr hq1, eq2.mpr hq2⟩, hout⟩

private noncomputable def sub61To41 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase61 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBSubcase41 P b pre.length (by simp) d' ∧ YBOutsideAgree P b pre.length rfl d d' } := by
  subst hγ
  obtain ⟨h3, hd0, hd1, hd2⟩ := (isYBSubcase61_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α (P.reflectionPerm α β) β
  obtain ⟨_, _, hw3, _, eq0, _, eq1, _, eq2, _⟩ := isYBThreeStep_edges_iff P b hcomm hαβ rfl h3
  obtain ⟨hab, hc, _⟩ := a2_local_roots P hcomm hαβ (d.1.1 ⟨pre.length, by simp⟩)
  obtain ⟨hsupp, hsgn, hqmid⟩ :=
    (qbg_qqq_iff P b hcomm hab _).mp ⟨eq0.mp hd0, eq1.mp hd1, eq2.mp hd2⟩
  let d' := mkCase4ActiveWalk P b hcomm hαβ rfl rfl (fun _ _ _ ↦ rfl) d hw3
    (qbgEdge_of_quantum P b (by rw [hc]; exact hqmid)) hsupp
  obtain ⟨hact, hu, hout⟩ := mkCase4ActiveWalk_props P b hcomm hαβ rfl rfl (fun _ _ _ ↦ rfl) d hw3
    (qbgEdge_of_quantum P b (by rw [hc]; exact hqmid)) hsupp
  obtain ⟨_, _, _, hq, _⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  rw [hu] at hq
  exact ⟨d', (isYBSubcase41_iff P b pre.length (by simp) d').mpr
    ⟨hact, by rw [hu, g0, g2]; exact hsgn.symm, hq.mpr hqmid⟩, hout⟩

private noncomputable def sub42To62 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase42 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBSubcase62 P b pre.length (by simp) d' ∧ YBOutsideAgree P b pre.length rfl d d' } := by
  obtain ⟨hact, hc, hα, hβ, hmid⟩ := (isYBSubcase42_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α γ β
  obtain ⟨hab, _, hsupp, hq, _⟩ := case4_qbg_data P b hcomm hαβ hγ hact
  rw [g0] at hc hα hβ; rw [g2] at hc hβ
  obtain ⟨hb0, hq1, hb2, hlt⟩ := (qbg_bqbq_iff P b hcomm hab _).mpr
    ⟨hsupp, by rwa [perm_apply_inv_eq], hc, by rwa [perm_apply_inv_eq], hq.mp hmid⟩
  have h4 := ((isYBCase4Active_iff P b pre.length (by simp) d).mp hact).1
  let d' := mkThreeStepWalk P b hcomm hαβ hγ rfl (fun _ _ _ ↦ rfl) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_bruhat P b hb0) (qbgEdge_of_quantum P b hq1)
    (qbgEdge_of_bruhat P b hb2)
  obtain ⟨h3, hu, hout⟩ := mkThreeStepWalk_props P b hcomm hαβ hγ rfl (fun _ _ _ ↦ rfl) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_bruhat P b hb0) (qbgEdge_of_quantum P b hq1)
    (qbgEdge_of_bruhat P b hb2)
  obtain ⟨_, _, _, hw3', _, eb0, eq1, _, _, eb2⟩ := isYBThreeStep_edges_iff P b hcomm hαβ hγ h3
  rw [hu] at hw3' eb0 eq1 eb2
  exact ⟨d', (isYBSubcase62_iff P b pre.length (by simp) d').mpr
    ⟨h3, eb0.mpr hb0, eq1.mpr hq1, eb2.mpr hb2, by rw [hu, hw3']; exact hlt⟩, hout⟩

private noncomputable def sub62To42 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase62 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBSubcase42 P b pre.length (by simp) d' ∧ YBOutsideAgree P b pre.length rfl d d' } := by
  subst hγ
  obtain ⟨h3, hd0, hd1, hd2, hlt⟩ := (isYBSubcase62_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α (P.reflectionPerm α β) β
  obtain ⟨_, _, hw3, hw3', _, eb0, eq1, _, _, eb2⟩ := isYBThreeStep_edges_iff P b hcomm hαβ rfl h3
  obtain ⟨hab, hc, _⟩ := a2_local_roots P hcomm hαβ (d.1.1 ⟨pre.length, by simp⟩)
  rw [hw3'] at hlt
  obtain ⟨hsupp, hα, hc', hβ, hqmid⟩ :=
    (qbg_bqbq_iff P b hcomm hab _).mp ⟨eb0.mp hd0, eq1.mp hd1, eb2.mp hd2, hlt⟩
  rw [perm_apply_inv_eq] at hα hβ
  let d' := mkCase4ActiveWalk P b hcomm hαβ rfl rfl (fun _ _ _ ↦ rfl) d hw3
    (qbgEdge_of_quantum P b (by rw [hc]; exact hqmid)) hsupp
  obtain ⟨hact, hu, hout⟩ := mkCase4ActiveWalk_props P b hcomm hαβ rfl rfl (fun _ _ _ ↦ rfl) d hw3
    (qbgEdge_of_quantum P b (by rw [hc]; exact hqmid)) hsupp
  obtain ⟨_, _, _, hq, _⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  rw [hu] at hq
  exact ⟨d', (isYBSubcase42_iff P b pre.length (by simp) d').mpr
    ⟨hact, by rw [hu, g0, g2]; exact hc', by rw [hu, g0]; exact hα,
      by rw [hu, g0, g2]; exact hβ, hq.mpr hqmid⟩, hout⟩

private noncomputable def sub45To65 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase45 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBSubcase65 P b pre.length (by simp) d' ∧ YBOutsideAgree P b pre.length rfl d d' } := by
  obtain ⟨hact, hα, hmid⟩ := (isYBSubcase45_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, _⟩ := ybWindow_get pre suf α γ β
  obtain ⟨hab, _, hsupp, _, hbr⟩ := case4_qbg_data P b hcomm hαβ hγ hact
  rw [g0] at hα
  obtain ⟨hb0, hb1, hq2, hgt⟩ := (qbg_bbqb_iff P b hcomm hab _).mpr
    ⟨hsupp, by rwa [perm_apply_inv_eq], hbr.mp hmid⟩
  have h4 := ((isYBCase4Active_iff P b pre.length (by simp) d).mp hact).1
  let d' := mkThreeStepWalk P b hcomm hαβ hγ rfl (fun _ _ _ ↦ rfl) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_bruhat P b hb0) (qbgEdge_of_bruhat P b hb1)
    (qbgEdge_of_quantum P b hq2)
  obtain ⟨h3, hu, hout⟩ := mkThreeStepWalk_props P b hcomm hαβ hγ rfl (fun _ _ _ ↦ rfl) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_bruhat P b hb0) (qbgEdge_of_bruhat P b hb1)
    (qbgEdge_of_quantum P b hq2)
  obtain ⟨_, _, _, hw3', _, eb0, _, eb1, eq2, _⟩ := isYBThreeStep_edges_iff P b hcomm hαβ hγ h3
  rw [hu] at hw3' eb0 eb1 eq2
  exact ⟨d', (isYBSubcase65_iff P b pre.length (by simp) d').mpr
    ⟨h3, eb0.mpr hb0, eb1.mpr hb1, eq2.mpr hq2, by rw [hu, hw3']; exact hgt⟩, hout⟩

private noncomputable def sub65To45 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase65 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBSubcase45 P b pre.length (by simp) d' ∧ YBOutsideAgree P b pre.length rfl d d' } := by
  subst hγ
  obtain ⟨h3, hd0, hd1, hd2, hgt⟩ := (isYBSubcase65_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, _⟩ := ybWindow_get pre suf α (P.reflectionPerm α β) β
  obtain ⟨_, _, hw3, hw3', _, eb0, _, eb1, eq2, _⟩ := isYBThreeStep_edges_iff P b hcomm hαβ rfl h3
  obtain ⟨hab, hc, _⟩ := a2_local_roots P hcomm hαβ (d.1.1 ⟨pre.length, by simp⟩)
  rw [hw3'] at hgt
  obtain ⟨hsupp, hα, hbmid⟩ :=
    (qbg_bbqb_iff P b hcomm hab _).mp ⟨eb0.mp hd0, eb1.mp hd1, eq2.mp hd2, hgt⟩
  rw [perm_apply_inv_eq] at hα
  let d' := mkCase4ActiveWalk P b hcomm hαβ rfl rfl (fun _ _ _ ↦ rfl) d hw3
    (qbgEdge_of_bruhat P b (by rw [hc]; exact hbmid)) hsupp
  obtain ⟨hact, hu, hout⟩ := mkCase4ActiveWalk_props P b hcomm hαβ rfl rfl (fun _ _ _ ↦ rfl) d hw3
    (qbgEdge_of_bruhat P b (by rw [hc]; exact hbmid)) hsupp
  obtain ⟨_, _, _, _, hbr⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  rw [hu] at hbr
  exact ⟨d', (isYBSubcase45_iff P b pre.length (by simp) d').mpr
    ⟨hact, by rw [hu, g0]; exact hα, hbr.mpr hbmid⟩, hout⟩

private noncomputable def sub46To66 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase46 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBSubcase66 P b pre.length (by simp) d' ∧ YBOutsideAgree P b pre.length rfl d d' } := by
  obtain ⟨hact, hβ, hmid⟩ := (isYBSubcase46_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α γ β
  obtain ⟨hab, _, hsupp, _, hbr⟩ := case4_qbg_data P b hcomm hαβ hγ hact
  rw [g0, g2] at hβ
  obtain ⟨hq0, hb1, hb2, hgt⟩ := (qbg_qbbb_iff P b hcomm hab _).mpr
    ⟨hsupp, by rwa [perm_apply_inv_eq], hbr.mp hmid⟩
  have h4 := ((isYBCase4Active_iff P b pre.length (by simp) d).mp hact).1
  let d' := mkThreeStepWalk P b hcomm hαβ hγ rfl (fun _ _ _ ↦ rfl) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_quantum P b hq0) (qbgEdge_of_bruhat P b hb1)
    (qbgEdge_of_bruhat P b hb2)
  obtain ⟨h3, hu, hout⟩ := mkThreeStepWalk_props P b hcomm hαβ hγ rfl (fun _ _ _ ↦ rfl) d
    (case4_mid_endpoints P b h4).1 (qbgEdge_of_quantum P b hq0) (qbgEdge_of_bruhat P b hb1)
    (qbgEdge_of_bruhat P b hb2)
  obtain ⟨_, _, _, hw3', eq0, _, _, eb1, _, eb2⟩ := isYBThreeStep_edges_iff P b hcomm hαβ hγ h3
  rw [hu] at hw3' eq0 eb1 eb2
  exact ⟨d', (isYBSubcase66_iff P b pre.length (by simp) d').mpr
    ⟨h3, eq0.mpr hq0, eb1.mpr hb1, eb2.mpr hb2, by rw [hu, hw3']; exact hgt⟩, hout⟩

private noncomputable def sub66To46 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w)
    (h : IsYBSubcase66 P b pre.length (by simp) d) :
    { d' : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w //
      IsYBSubcase46 P b pre.length (by simp) d' ∧ YBOutsideAgree P b pre.length rfl d d' } := by
  subst hγ
  obtain ⟨h3, hd0, hd1, hd2, hgt⟩ := (isYBSubcase66_iff P b pre.length (by simp) d).mp h
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α (P.reflectionPerm α β) β
  obtain ⟨_, _, hw3, hw3', eq0, _, _, eb1, _, eb2⟩ := isYBThreeStep_edges_iff P b hcomm hαβ rfl h3
  obtain ⟨hab, hc, _⟩ := a2_local_roots P hcomm hαβ (d.1.1 ⟨pre.length, by simp⟩)
  rw [hw3'] at hgt
  obtain ⟨hsupp, hβ, hbmid⟩ :=
    (qbg_qbbb_iff P b hcomm hab _).mp ⟨eq0.mp hd0, eb1.mp hd1, eb2.mp hd2, hgt⟩
  rw [perm_apply_inv_eq] at hβ
  let d' := mkCase4ActiveWalk P b hcomm hαβ rfl rfl (fun _ _ _ ↦ rfl) d hw3
    (qbgEdge_of_bruhat P b (by rw [hc]; exact hbmid)) hsupp
  obtain ⟨hact, hu, hout⟩ := mkCase4ActiveWalk_props P b hcomm hαβ rfl rfl (fun _ _ _ ↦ rfl) d hw3
    (qbgEdge_of_bruhat P b (by rw [hc]; exact hbmid)) hsupp
  obtain ⟨_, _, _, _, hbr⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  rw [hu] at hbr
  exact ⟨d', (isYBSubcase46_iff P b pre.length (by simp) d').mpr
    ⟨hact, by rw [hu, g0, g2]; exact hβ, hbr.mpr hbmid⟩, hout⟩

/-- **Same-path canceling involution** on `IsYBCase46Cancel`, pairing
`4.1 ↔ 6.1`, `4.2 ↔ 6.2`, `4.5 ↔ 6.5`, and `4.6 ↔ 6.6` within `Γ`. -/
noncomputable def ybCase46CancelInv (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (d : { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase46Cancel P b pre.length (by simp) d }) :
    { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase46Cancel P b pre.length (by simp) d } := by
  classical
  exact
    if h : IsYBSubcase41 P b pre.length (by simp) d.1 then
      let r := sub41To61 P b hcomm hαβ rfl d.1 h
      ⟨r.1, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl r.2.1⟩
    else if h : IsYBSubcase42 P b pre.length (by simp) d.1 then
      let r := sub42To62 P b hcomm hαβ rfl d.1 h
      ⟨r.1, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl r.2.1⟩
    else if h : IsYBSubcase45 P b pre.length (by simp) d.1 then
      let r := sub45To65 P b hcomm hαβ rfl d.1 h
      ⟨r.1, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl r.2.1⟩
    else if h : IsYBSubcase46 P b pre.length (by simp) d.1 then
      let r := sub46To66 P b hcomm hαβ rfl d.1 h
      ⟨r.1, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr r.2.1⟩
    else if h : IsYBSubcase61 P b pre.length (by simp) d.1 then
      let r := sub61To41 P b hcomm hαβ rfl d.1 h
      ⟨r.1, Or.inl r.2.1⟩
    else if h : IsYBSubcase62 P b pre.length (by simp) d.1 then
      let r := sub62To42 P b hcomm hαβ rfl d.1 h
      ⟨r.1, Or.inr <| Or.inl r.2.1⟩
    else if h : IsYBSubcase65 P b pre.length (by simp) d.1 then
      let r := sub65To45 P b hcomm hαβ rfl d.1 h
      ⟨r.1, Or.inr <| Or.inr <| Or.inl r.2.1⟩
    else
      let h66 : IsYBSubcase66 P b pre.length (by simp) d.1 := by
        rcases (isYBCase46Cancel_iff P b pre.length (by simp) d.1).mp d.2 with
          h | h | h | h | h | h | h | h <;> first | contradiction | exact h
      let r := sub66To46 P b hcomm hαβ rfl d.1 h66
      ⟨r.1, Or.inr <| Or.inr <| Or.inr <| Or.inl r.2.1⟩

private lemma ybCase46CancelInv_eval (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (d : { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase46Cancel P b pre.length (by simp) d }) :
    (∀ h : IsYBSubcase41 P b pre.length (by simp) d.1,
      (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 = (sub41To61 P b hcomm hαβ rfl d.1 h).1) ∧
    (∀ h : IsYBSubcase42 P b pre.length (by simp) d.1,
      (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 = (sub42To62 P b hcomm hαβ rfl d.1 h).1) ∧
    (∀ h : IsYBSubcase45 P b pre.length (by simp) d.1,
      (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 = (sub45To65 P b hcomm hαβ rfl d.1 h).1) ∧
    (∀ h : IsYBSubcase46 P b pre.length (by simp) d.1,
      (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 = (sub46To66 P b hcomm hαβ rfl d.1 h).1) ∧
    (∀ h : IsYBSubcase61 P b pre.length (by simp) d.1,
      (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 = (sub61To41 P b hcomm hαβ rfl d.1 h).1) ∧
    (∀ h : IsYBSubcase62 P b pre.length (by simp) d.1,
      (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 = (sub62To42 P b hcomm hαβ rfl d.1 h).1) ∧
    (∀ h : IsYBSubcase65 P b pre.length (by simp) d.1,
      (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 = (sub65To45 P b hcomm hαβ rfl d.1 h).1) ∧
    (∀ h : IsYBSubcase66 P b pre.length (by simp) d.1,
      (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 = (sub66To46 P b hcomm hαβ rfl d.1 h).1) := by
  have hd4 := isYBSubcase4_pairwise_disjoint P b hcomm hαβ rfl d.1
  have hu6 := isYBSubcase6_unique P b pre.length (by simp) d.1
  have h46 : IsWindowMiddleMove P b pre.length (by simp) d.1 →
      IsWindowAllMove P b pre.length (by simp) d.1 → False :=
    not_isYBCase4_and_isYBThreeStep P b (by simp)
  have a41 := fun h ↦ ((isYBCase4Active_iff P b pre.length (by simp) d.1).mp
    ((isYBSubcase41_iff P b pre.length (by simp) d.1).mp h).1).1
  have a42 := fun h ↦ ((isYBCase4Active_iff P b pre.length (by simp) d.1).mp
    ((isYBSubcase42_iff P b pre.length (by simp) d.1).mp h).1).1
  have a45 := fun h ↦ ((isYBCase4Active_iff P b pre.length (by simp) d.1).mp
    ((isYBSubcase45_iff P b pre.length (by simp) d.1).mp h).1).1
  have a46 := fun h ↦ ((isYBCase4Active_iff P b pre.length (by simp) d.1).mp
    ((isYBSubcase46_iff P b pre.length (by simp) d.1).mp h).1).1
  have t61 := fun h ↦ ((isYBSubcase61_iff P b pre.length (by simp) d.1).mp h).1
  have t62 := fun h ↦ ((isYBSubcase62_iff P b pre.length (by simp) d.1).mp h).1
  have t65 := fun h ↦ ((isYBSubcase65_iff P b pre.length (by simp) d.1).mp h).1
  have t66 := fun h ↦ ((isYBSubcase66_iff P b pre.length (by simp) d.1).mp h).1
  have n4 : IsWindowAllMove P b pre.length (by simp) d.1 →
      ¬ IsYBSubcase41 P b pre.length (by simp) d.1 ∧
      ¬ IsYBSubcase42 P b pre.length (by simp) d.1 ∧
      ¬ IsYBSubcase45 P b pre.length (by simp) d.1 ∧
      ¬ IsYBSubcase46 P b pre.length (by simp) d.1 := fun h3 ↦
    ⟨fun h1 ↦ h46 (a41 h1) h3, fun h2 ↦ h46 (a42 h2) h3,
     fun h5 ↦ h46 (a45 h5) h3, fun h6 ↦ h46 (a46 h6) h3⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> unfold ybCase46CancelInv
  · rw [dite_eq_left h]
  · rw [dite_eq_right (fun h1 ↦ hd4.1 ⟨h1, h⟩), dite_eq_left h]
  · rw [dite_eq_right (fun h1 ↦ hd4.2.2.2.2.2.2.2.2.2.1 (Or.inl h1) (Or.inl h)),
      dite_eq_right (fun h2 ↦ hd4.2.2.2.2.2.2.2.2.2.1 (Or.inr <| Or.inl h2) (Or.inl h)),
      dite_eq_left h]
  · rw [dite_eq_right (fun h1 ↦ hd4.2.2.2.2.2.2.2.2.2.1 (Or.inl h1) (Or.inr <| Or.inl h)),
      dite_eq_right (fun h2 ↦ hd4.2.2.2.2.2.2.2.2.2.1 (Or.inr <| Or.inl h2) (Or.inr <| Or.inl h)),
      dite_eq_right (fun h5 ↦ hd4.2.2.2.2.2.2.1 ⟨h5, h⟩), dite_eq_left h]
  · obtain ⟨n1, n2, n5, n6⟩ := n4 (t61 h)
    rw [dite_eq_right n1, dite_eq_right n2, dite_eq_right n5, dite_eq_right n6, dite_eq_left h]
  · obtain ⟨n1, n2, n5, n6⟩ := n4 (t62 h)
    rw [dite_eq_right n1, dite_eq_right n2, dite_eq_right n5, dite_eq_right n6,
      dite_eq_right (fun k1 : IsYBSubcase61 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (0 : Fin 10) (1 : Fin 10) k1 h) (by decide)),
      dite_eq_left h]
  · obtain ⟨n1, n2, n5, n6⟩ := n4 (t65 h)
    rw [dite_eq_right n1, dite_eq_right n2, dite_eq_right n5, dite_eq_right n6,
      dite_eq_right (fun k1 : IsYBSubcase61 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (0 : Fin 10) (4 : Fin 10) k1 h) (by decide)),
      dite_eq_right (fun k2 : IsYBSubcase62 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (1 : Fin 10) (4 : Fin 10) k2 h) (by decide)),
      dite_eq_left h]
  · obtain ⟨n1, n2, n5, n6⟩ := n4 (t66 h)
    rw [dite_eq_right n1, dite_eq_right n2, dite_eq_right n5, dite_eq_right n6,
      dite_eq_right (fun k1 : IsYBSubcase61 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (0 : Fin 10) (5 : Fin 10) k1 h) (by decide)),
      dite_eq_right (fun k2 : IsYBSubcase62 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (1 : Fin 10) (5 : Fin 10) k2 h) (by decide)),
      dite_eq_right (fun k5 : IsYBSubcase65 P b pre.length (by simp) d.1 ↦
        absurd (hu6 (4 : Fin 10) (5 : Fin 10) k5 h) (by decide))]

private lemma ybCase46CancelInv_outside (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (d : { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase46Cancel P b pre.length (by simp) d }) :
    YBOutsideAgree P b pre.length rfl d.1 (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 := by
  have ev := ybCase46CancelInv_eval P b hcomm pre suf hαβ w d
  rcases (isYBCase46Cancel_iff P b pre.length (by simp) d.1).mp d.2 with
    h | h | h | h | h | h | h | h
  · exact (ev.1 h).symm ▸ (sub41To61 P b hcomm hαβ rfl d.1 h).2.2
  · exact (ev.2.1 h).symm ▸ (sub42To62 P b hcomm hαβ rfl d.1 h).2.2
  · exact (ev.2.2.1 h).symm ▸ (sub45To65 P b hcomm hαβ rfl d.1 h).2.2
  · exact (ev.2.2.2.1 h).symm ▸ (sub46To66 P b hcomm hαβ rfl d.1 h).2.2
  · exact (ev.2.2.2.2.1 h).symm ▸ (sub61To41 P b hcomm hαβ rfl d.1 h).2.2
  · exact (ev.2.2.2.2.2.1 h).symm ▸ (sub62To42 P b hcomm hαβ rfl d.1 h).2.2
  · exact (ev.2.2.2.2.2.2.1 h).symm ▸ (sub65To45 P b hcomm hαβ rfl d.1 h).2.2
  · exact (ev.2.2.2.2.2.2.2 h).symm ▸ (sub66To46 P b hcomm hαβ rfl d.1 h).2.2

/-- `ybCase46CancelInv` is an involution. -/
theorem ybCase46CancelInv_involutive (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup) :
    Function.Involutive (ybCase46CancelInv P b hcomm pre suf hαβ w) := by
  intro d
  set f := ybCase46CancelInv P b hcomm pre suf hαβ w
  have ev := ybCase46CancelInv_eval P b hcomm pre suf hαβ w d
  have ev' := ybCase46CancelInv_eval P b hcomm pre suf hαβ w (f d)
  have hout := ybOutsideAgree_trans P b (ybCase46CancelInv_outside P b hcomm pre suf hαβ w d)
    (ybCase46CancelInv_outside P b hcomm pre suf hαβ w (f d))
  refine Subtype.ext ?_
  rcases (isYBCase46Cancel_iff P b pre.length (by simp) d.1).mp d.2 with
    h | h | h | h | h | h | h | h
  · have h61 : IsYBSubcase61 P b pre.length (by simp) (f d).1 :=
      (ev.1 h).symm ▸ (sub41To61 P b hcomm hαβ rfl d.1 h).2.1
    have h41' : IsYBSubcase41 P b pre.length (by simp) (f (f d)).1 :=
      (ev'.2.2.2.2.1 h61).symm ▸ (sub61To41 P b hcomm hαβ rfl (f d).1 h61).2.1
    exact eq_of_isYBCase4Active_outside P b hcomm hαβ rfl
      ((isYBSubcase41_iff ..).mp h).1 ((isYBSubcase41_iff ..).mp h41').1 hout
  · have h62 : IsYBSubcase62 P b pre.length (by simp) (f d).1 :=
      (ev.2.1 h).symm ▸ (sub42To62 P b hcomm hαβ rfl d.1 h).2.1
    have h42' : IsYBSubcase42 P b pre.length (by simp) (f (f d)).1 :=
      (ev'.2.2.2.2.2.1 h62).symm ▸ (sub62To42 P b hcomm hαβ rfl (f d).1 h62).2.1
    exact eq_of_isYBCase4Active_outside P b hcomm hαβ rfl
      ((isYBSubcase42_iff ..).mp h).1 ((isYBSubcase42_iff ..).mp h42').1 hout
  · have h65 : IsYBSubcase65 P b pre.length (by simp) (f d).1 :=
      (ev.2.2.1 h).symm ▸ (sub45To65 P b hcomm hαβ rfl d.1 h).2.1
    have h45' : IsYBSubcase45 P b pre.length (by simp) (f (f d)).1 :=
      (ev'.2.2.2.2.2.2.1 h65).symm ▸ (sub65To45 P b hcomm hαβ rfl (f d).1 h65).2.1
    exact eq_of_isYBCase4Active_outside P b hcomm hαβ rfl
      ((isYBSubcase45_iff ..).mp h).1 ((isYBSubcase45_iff ..).mp h45').1 hout
  · have h66 : IsYBSubcase66 P b pre.length (by simp) (f d).1 :=
      (ev.2.2.2.1 h).symm ▸ (sub46To66 P b hcomm hαβ rfl d.1 h).2.1
    have h46' : IsYBSubcase46 P b pre.length (by simp) (f (f d)).1 :=
      (ev'.2.2.2.2.2.2.2 h66).symm ▸ (sub66To46 P b hcomm hαβ rfl (f d).1 h66).2.1
    exact eq_of_isYBCase4Active_outside P b hcomm hαβ rfl
      ((isYBSubcase46_iff ..).mp h).1 ((isYBSubcase46_iff ..).mp h46').1 hout
  · have h41 : IsYBSubcase41 P b pre.length (by simp) (f d).1 :=
      (ev.2.2.2.2.1 h).symm ▸ (sub61To41 P b hcomm hαβ rfl d.1 h).2.1
    have h61' : IsYBSubcase61 P b pre.length (by simp) (f (f d)).1 :=
      (ev'.1 h41).symm ▸ (sub41To61 P b hcomm hαβ rfl (f d).1 h41).2.1
    exact eq_of_isYBThreeStep_outside P b hcomm hαβ rfl
      ((isYBSubcase61_iff ..).mp h).1 ((isYBSubcase61_iff ..).mp h61').1 hout
  · have h42 : IsYBSubcase42 P b pre.length (by simp) (f d).1 :=
      (ev.2.2.2.2.2.1 h).symm ▸ (sub62To42 P b hcomm hαβ rfl d.1 h).2.1
    have h62' : IsYBSubcase62 P b pre.length (by simp) (f (f d)).1 :=
      (ev'.2.1 h42).symm ▸ (sub42To62 P b hcomm hαβ rfl (f d).1 h42).2.1
    exact eq_of_isYBThreeStep_outside P b hcomm hαβ rfl
      ((isYBSubcase62_iff ..).mp h).1 ((isYBSubcase62_iff ..).mp h62').1 hout
  · have h45 : IsYBSubcase45 P b pre.length (by simp) (f d).1 :=
      (ev.2.2.2.2.2.2.1 h).symm ▸ (sub65To45 P b hcomm hαβ rfl d.1 h).2.1
    have h65' : IsYBSubcase65 P b pre.length (by simp) (f (f d)).1 :=
      (ev'.2.2.1 h45).symm ▸ (sub45To65 P b hcomm hαβ rfl (f d).1 h45).2.1
    exact eq_of_isYBThreeStep_outside P b hcomm hαβ rfl
      ((isYBSubcase65_iff ..).mp h).1 ((isYBSubcase65_iff ..).mp h65').1 hout
  · have h46 : IsYBSubcase46 P b pre.length (by simp) (f d).1 :=
      (ev.2.2.2.2.2.2.2 h).symm ▸ (sub66To46 P b hcomm hαβ rfl d.1 h).2.1
    have h66' : IsYBSubcase66 P b pre.length (by simp) (f (f d)).1 :=
      (ev'.2.2.2.1 h46).symm ▸ (sub46To66 P b hcomm hαβ rfl (f d).1 h46).2.1
    exact eq_of_isYBThreeStep_outside P b hcomm hαβ rfl
      ((isYBSubcase66_iff ..).mp h).1 ((isYBSubcase66_iff ..).mp h66').1 hout

/-- `ybCase46CancelInv` has no fixed points (every Case 4 walk maps to a Case 6 walk and
conversely). -/
theorem ybCase46CancelInv_ne (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (d : { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase46Cancel P b pre.length (by simp) d }) :
    ybCase46CancelInv P b hcomm pre suf hαβ w d ≠ d := by
  intro heq
  have hd : (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 = d.1 := congrArg Subtype.val heq
  have ev := ybCase46CancelInv_eval P b hcomm pre suf hαβ w d
  rcases (isYBCase46Cancel_iff P b pre.length (by simp) d.1).mp d.2 with
    h | h | h | h | h | h | h | h
  · exact not_isYBCase4_and_isYBThreeStep P b (by simp)
      ((isYBCase4Active_iff ..).mp ((isYBSubcase41_iff ..).mp h).1).1
      (by rw [← hd, ev.1 h]; exact ((isYBSubcase61_iff ..).mp
        (sub41To61 P b hcomm hαβ rfl d.1 h).2.1).1)
  · exact not_isYBCase4_and_isYBThreeStep P b (by simp)
      ((isYBCase4Active_iff ..).mp ((isYBSubcase42_iff ..).mp h).1).1
      (by rw [← hd, ev.2.1 h]; exact ((isYBSubcase62_iff ..).mp
        (sub42To62 P b hcomm hαβ rfl d.1 h).2.1).1)
  · exact not_isYBCase4_and_isYBThreeStep P b (by simp)
      ((isYBCase4Active_iff ..).mp ((isYBSubcase45_iff ..).mp h).1).1
      (by rw [← hd, ev.2.2.1 h]; exact ((isYBSubcase65_iff ..).mp
        (sub45To65 P b hcomm hαβ rfl d.1 h).2.1).1)
  · exact not_isYBCase4_and_isYBThreeStep P b (by simp)
      ((isYBCase4Active_iff ..).mp ((isYBSubcase46_iff ..).mp h).1).1
      (by rw [← hd, ev.2.2.2.1 h]; exact ((isYBSubcase66_iff ..).mp
        (sub46To66 P b hcomm hαβ rfl d.1 h).2.1).1)
  · exact not_isYBCase4_and_isYBThreeStep P b (by simp)
      (by rw [← hd, ev.2.2.2.2.1 h]; exact ((isYBCase4Active_iff ..).mp
        ((isYBSubcase41_iff ..).mp (sub61To41 P b hcomm hαβ rfl d.1 h).2.1).1).1)
      ((isYBSubcase61_iff ..).mp h).1
  · exact not_isYBCase4_and_isYBThreeStep P b (by simp)
      (by rw [← hd, ev.2.2.2.2.2.1 h]; exact ((isYBCase4Active_iff ..).mp
        ((isYBSubcase42_iff ..).mp (sub62To42 P b hcomm hαβ rfl d.1 h).2.1).1).1)
      ((isYBSubcase62_iff ..).mp h).1
  · exact not_isYBCase4_and_isYBThreeStep P b (by simp)
      (by rw [← hd, ev.2.2.2.2.2.2.1 h]; exact ((isYBCase4Active_iff ..).mp
        ((isYBSubcase45_iff ..).mp (sub65To45 P b hcomm hαβ rfl d.1 h).2.1).1).1)
      ((isYBSubcase65_iff ..).mp h).1
  · exact not_isYBCase4_and_isYBThreeStep P b (by simp)
      (by rw [← hd, ev.2.2.2.2.2.2.2 h]; exact ((isYBCase4Active_iff ..).mp
        ((isYBSubcase46_iff ..).mp (sub66To46 P b hcomm hαβ rfl d.1 h).2.1).1).1)
      ((isYBSubcase66_iff ..).mp h).1

private lemma sub41To61_oppInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (h : IsYBSubcase41 P b pre.length (by simp) d) :
    YBOppInv P b lam d (sub41To61 P b hcomm hαβ rfl d h).1 := by
  obtain ⟨hact, hsgn, hmid⟩ := (isYBSubcase41_iff P b pre.length (by simp) d).mp h
  obtain ⟨hab, hc, hsupp, hq, _⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  rw [(ybWindow_get pre suf α _ β).1, (ybWindow_get pre suf α _ β).2.2] at hsgn
  have hqqq := (qbg_qqq_iff P b hcomm hab _).mpr ⟨hsupp, hsgn.symm, hq.mp hmid⟩
  obtain ⟨_, _, _, ha_c, ha_ac⟩ := qbg_qqq_signs P b hcomm hab hqqq
  have hs1 := rootSign_eq_of_iff P b ha_c
  have hs2 := rootSign_eq_of_iff P b ha_ac
  have hr := (sub41To61 P b hcomm hαβ rfl d h).2
  exact ybCase4_vs_threeStep_samePath_oppInv P b hcomm hlam hαβ hΓ hact
    ((isYBSubcase61_iff ..).mp hr.1).1 hr.2.1 hr.2.2
    (ybInd_pos (by rw [hc]; exact hq.mp hmid)) (ybInd_pos hqqq.1)
    (ybInd_pos hqqq.2.1) (ybInd_pos hqqq.2.2) (by rw [hc, ← hs1, hs2])
    (by rw [hc, ← hs2]; ring) (by rw [hc, ← hs1, hs2])

private lemma sub42To62_oppInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (h : IsYBSubcase42 P b pre.length (by simp) d) :
    YBOppInv P b lam d (sub42To62 P b hcomm hαβ rfl d h).1 := by
  obtain ⟨hact, hc', hα, hβ, hmid⟩ := (isYBSubcase42_iff P b pre.length (by simp) d).mp h
  obtain ⟨hab, hc, hsupp, hq, _⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  obtain ⟨g0, _, g2⟩ := ybWindow_get pre suf α (P.reflectionPerm α β) β
  rw [g0] at hc' hα hβ; rw [g2] at hc' hβ
  have hbqb := (qbg_bqbq_iff P b hcomm hab _).mpr
    ⟨hsupp, by rwa [perm_apply_inv_eq], hc', by rwa [perm_apply_inv_eq], hq.mp hmid⟩
  obtain ⟨hc_na, hac_na, _, _, _⟩ := qbg_bqbq_signs P b hcomm hab hbqb
  have hs1 := rootSign_eq_neg_of_iff_not P b hc_na
  have hs2 := rootSign_eq_neg_of_iff_not P b hac_na
  have hr := (sub42To62 P b hcomm hαβ rfl d h).2
  exact ybCase4_vs_threeStep_samePath_oppInv P b hcomm hlam hαβ hΓ hact
    ((isYBSubcase62_iff ..).mp hr.1).1 hr.2.1 hr.2.2
    (ybInd_pos (by rw [hc]; exact hq.mp hmid))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbqb.1)) (ybInd_pos hbqb.2.1)
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbqb.2.2.1))
    (by rw [hc, hs1, hs2]) (by rw [hc, hs2]; ring) (by rw [hc, hs1, hs2])

private lemma sub45To65_oppInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (h : IsYBSubcase45 P b pre.length (by simp) d) :
    YBOppInv P b lam d (sub45To65 P b hcomm hαβ rfl d h).1 := by
  obtain ⟨hact, hα, hmid⟩ := (isYBSubcase45_iff P b pre.length (by simp) d).mp h
  obtain ⟨hab, hc, hsupp, _, hbr⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  rw [(ybWindow_get pre suf α _ β).1] at hα
  have hbbq := (qbg_bbqb_iff P b hcomm hab _).mpr
    ⟨hsupp, by rwa [perm_apply_inv_eq], hbr.mp hmid⟩
  obtain ⟨_, _, _, hac_c⟩ := qbg_bbqb_signs P b hcomm hab hbbq
  have hs := rootSign_eq_of_iff P b hac_c
  have hr := (sub45To65 P b hcomm hαβ rfl d h).2
  exact ybCase4_vs_threeStep_samePath_oppInv P b hcomm hlam hαβ hΓ hact
    ((isYBSubcase65_iff ..).mp hr.1).1 hr.2.1 hr.2.2
    (ybInd_neg (by rw [hc]; exact ybNot_isQuantumEdge_of_isBruhatEdge P b (hbr.mp hmid)))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbbq.1))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hbbq.2.1))
    (ybInd_pos hbbq.2.2.1) (by rw [hc, hs]) (by ring) (by ring)

private lemma sub46To66_oppInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup} (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (h : IsYBSubcase46 P b pre.length (by simp) d) :
    YBOppInv P b lam d (sub46To66 P b hcomm hαβ rfl d h).1 := by
  obtain ⟨hact, hβ, hmid⟩ := (isYBSubcase46_iff P b pre.length (by simp) d).mp h
  obtain ⟨hab, hc, hsupp, _, hbr⟩ := case4_qbg_data P b hcomm hαβ rfl hact
  rw [(ybWindow_get pre suf α _ β).1, (ybWindow_get pre suf α _ β).2.2] at hβ
  have hqbb := (qbg_qbbb_iff P b hcomm hab _).mpr
    ⟨hsupp, by rwa [perm_apply_inv_eq], hbr.mp hmid⟩
  obtain ⟨_, _, _, hac_c⟩ := qbg_qbbb_signs P b hcomm hab hqbb
  have hs := rootSign_eq_of_iff P b hac_c
  have hr := (sub46To66 P b hcomm hαβ rfl d h).2
  exact ybCase4_vs_threeStep_samePath_oppInv P b hcomm hlam hαβ hΓ hact
    ((isYBSubcase66_iff ..).mp hr.1).1 hr.2.1 hr.2.2
    (ybInd_neg (by rw [hc]; exact ybNot_isQuantumEdge_of_isBruhatEdge P b (hbr.mp hmid)))
    (ybInd_pos hqbb.1) (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hqbb.2.1))
    (ybInd_neg (ybNot_isQuantumEdge_of_isBruhatEdge P b hqbb.2.2.1))
    (by rw [hc, hs]) (by ring) (by ring)

/-- `ybCase46CancelInv` reverses `walkSign` while preserving `walkEnd`, `qwt`, `qwtCoroot`,
`walkWt`, and `walkDeg`. -/
theorem ybCase46CancelInv_oppInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    (w : P.weylGroup)
    (d : { d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase46Cancel P b pre.length (by simp) d }) :
    YBOppInv P b lam d.1 (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 := by
  have ev := ybCase46CancelInv_eval P b hcomm pre suf hαβ w d
  have hinv := ybCase46CancelInv_involutive P b hcomm pre suf hαβ w d
  have ev' := ybCase46CancelInv_eval P b hcomm pre suf hαβ w
    (ybCase46CancelInv P b hcomm pre suf hαβ w d)
  rcases (isYBCase46Cancel_iff P b pre.length (by simp) d.1).mp d.2 with
    h | h | h | h | h | h | h | h
  · rw [ev.1 h]; exact sub41To61_oppInv P b hcomm hlam hαβ hΓ d.1 h
  · rw [ev.2.1 h]; exact sub42To62_oppInv P b hcomm hlam hαβ hΓ d.1 h
  · rw [ev.2.2.1 h]; exact sub45To65_oppInv P b hcomm hlam hαβ hΓ d.1 h
  · rw [ev.2.2.2.1 h]; exact sub46To66_oppInv P b hcomm hlam hαβ hΓ d.1 h
  · have h41 : IsYBSubcase41 P b pre.length (by simp)
        (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 :=
      (ev.2.2.2.2.1 h) ▸ (sub61To41 P b hcomm hαβ rfl d.1 h).2.1
    have hback := sub41To61_oppInv P b hcomm hlam hαβ hΓ _ h41
    rw [← ev'.1 h41, hinv] at hback; exact hback.symm
  · have h42 : IsYBSubcase42 P b pre.length (by simp)
        (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 :=
      (ev.2.2.2.2.2.1 h) ▸ (sub62To42 P b hcomm hαβ rfl d.1 h).2.1
    have hback := sub42To62_oppInv P b hcomm hlam hαβ hΓ _ h42
    rw [← ev'.2.1 h42, hinv] at hback; exact hback.symm
  · have h45 : IsYBSubcase45 P b pre.length (by simp)
        (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 :=
      (ev.2.2.2.2.2.2.1 h) ▸ (sub65To45 P b hcomm hαβ rfl d.1 h).2.1
    have hback := sub45To65_oppInv P b hcomm hlam hαβ hΓ _ h45
    rw [← ev'.2.2.1 h45, hinv] at hback; exact hback.symm
  · have h46 : IsYBSubcase46 P b pre.length (by simp)
        (ybCase46CancelInv P b hcomm pre suf hαβ w d).1 :=
      (ev.2.2.2.2.2.2.2 h) ▸ (sub66To46 P b hcomm hαβ rfl d.1 h).2.1
    have hback := sub46To66_oppInv P b hcomm hlam hαβ hΓ _ h46
    rw [← ev'.2.2.2.1 h46, hinv] at hback; exact hback.symm

end SamePathCancel

end RootPairing.SemiInfiniteFlag
