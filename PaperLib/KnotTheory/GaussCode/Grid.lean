module

public import TauCeti.KnotTheory.GaussCode.Grid
public import TauCeti.KnotTheory.GaussCode.PDCode.Basepoint
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Seifert

/-!
# Base-Column Independence and Diagrammatic Symmetries of Knot Grids

For an $n \times n$ toroidal knot grid diagram `G : TauCeti.GridDiagram n` (`hG : G.IsKnot`),
starting the traversal at the $X$-marking of `c₀ : Fin n` produces the based oriented Gauss code
`hG.gaussCode c₀` and its oriented planar-diagram code `(hG.gaussCode c₀).toOrientedPDCode`. This
module establishes base-column independence (`G.componentPerm` shifts `hG.visitEquiv` by a power of
`finRotate`, leaving `(hG.gaussCode c₀).forgetBasepoint` invariant up to crossing relabeling and
`(hG.gaussCode c₀).toOrientedPDCode` Reidemeister invariant) together with the exact Gauss-code
effects of row reflection, column reflection, coordinate half-turn rotation, and marking exchange.

## Main declarations

- `TauCeti.GridDiagram.IsKnot.traversalIndex_componentPerm_self`,
  `TauCeti.GridDiagram.IsKnot.traversalIndex_componentPerm_of_ne`,
  `TauCeti.GridDiagram.IsKnot.traversalIndex_eq_traversalIndex_componentPerm_add_one`: shift laws
  for column traversal indices under `G.componentPerm`.
- `TauCeti.GridDiagram.IsKnot.exists_visitEquiv_componentPerm`,
  `TauCeti.GridDiagram.IsKnot.exists_gaussCode_componentPerm_eq_relabel_rotateBasepoint_pow`,
  `TauCeti.GridDiagram.IsKnot.exists_gaussCode_eq_relabel_rotateBasepoint_pow`,
  `TauCeti.GridDiagram.IsKnot.exists_forgetBasepoint_gaussCode_eq_relabel`,
  `TauCeti.GridDiagram.IsKnot.exists_toOrientedPDCode_gaussCode_eq_relabel`,
  `TauCeti.GridDiagram.IsKnot.reidemeisterEquiv_toOrientedPDCode_gaussCode`,
  `TauCeti.GridDiagram.IsKnot.jonesPolynomial_toOrientedPDCode_gaussCode_eq`,
  `TauCeti.GridDiagram.IsKnot.normalizedKauffmanBracket_toOrientedPDCode_gaussCode_eq`,
  `TauCeti.GridDiagram.IsKnot.writhe_gaussCode_eq`,
  `TauCeti.GridDiagram.IsKnot.card_seifertCircle_toOrientedPDCode_gaussCode_eq`: base-column
  independence of Gauss codes, planar-diagram classes, and knot invariants.
- `TauCeti.GridDiagram.IsKnot.sigma_mk_gaussCode_relabelRows_revPerm`,
  `TauCeti.GridDiagram.IsKnot.sigma_mk_gaussCode_relabelColumns_revPerm`,
  `TauCeti.GridDiagram.IsKnot.sigma_mk_gaussCode_rotate`,
  `TauCeti.GridDiagram.IsKnot.exists_sigma_mk_gaussCode_swapMarkings_eq`,
  `TauCeti.GridDiagram.writhe_gaussCode_relabelRows_revPerm_torusLink_one_two`,
  `TauCeti.GridDiagram.writhe_gaussCode_relabelColumns_revPerm_torusLink_one_two`,
  `TauCeti.GridDiagram.exists_isKnot_writhe_gaussCode_relabelRows_revPerm_ne`: exact Gauss-code
  symmetry formulas and right-handed $5 \times 5$ trefoil witnesses.
-/

public section

noncomputable section

open Set Function

namespace TauCeti.GridDiagram

variable {n : ℕ}

/-! ### Component-permutation order and traversal-index shifts -/

section TraversalIndex

variable {G : GridDiagram n}

/-- On an $n \times n$ knot grid diagram, the column component permutation has order $n$. -/
theorem IsKnot.orderOf_componentPerm (hG : G.IsKnot) : orderOf G.componentPerm = n := by
  rw [(G.isKnot_iff_componentPerm_isCycle.mp hG).orderOf, G.support_componentPerm]; simp

/-- Iterating `G.componentPerm` $n$ times on an $n \times n$ knot grid is the identity. -/
@[simp] theorem IsKnot.componentPerm_pow_self (hG : G.IsKnot) : G.componentPerm ^ n = 1 := by
  simpa only [hG.orderOf_componentPerm] using pow_orderOf_eq_one G.componentPerm

/-- A step count $t < n$ equals `hG.traversalIndex c₀ c` iff `(G.componentPerm ^ t) c₀ = c`. -/
theorem IsKnot.traversalIndex_eq_iff (hG : G.IsKnot) {c₀ c : Fin n} {t : ℕ} (ht : t < n) :
    hG.traversalIndex c₀ c = t ↔ (G.componentPerm ^ t) c₀ = c := by
  refine ⟨fun h ↦ h ▸ hG.pow_traversalIndex_apply c₀ c, fun h ↦ ?_⟩
  have hinj : hG.traversal c₀ ⟨hG.traversalIndex c₀ c, hG.traversalIndex_lt c₀ c⟩ =
      hG.traversal c₀ ⟨t, ht⟩ := by simp [h]
  exact congrArg Fin.val ((hG.traversal c₀).injective hinj)

/-- A column has traversal index $0$ from `c₀` if and only if it equals `c₀`. -/
@[simp] theorem IsKnot.traversalIndex_eq_zero_iff (hG : G.IsKnot) {c₀ c : Fin n} :
    hG.traversalIndex c₀ c = 0 ↔ c = c₀ := by
  rw [hG.traversalIndex_eq_iff (Nat.pos_of_ne_zero hG.ne_zero), pow_zero]; simp [eq_comm]

/-- Every column distinct from `c₀` has positive traversal index from `c₀`. -/
theorem IsKnot.traversalIndex_pos_of_ne (hG : G.IsKnot) {c₀ c : Fin n} (hc : c ≠ c₀) :
    0 < hG.traversalIndex c₀ c :=
  Nat.pos_of_ne_zero (mt hG.traversalIndex_eq_zero_iff.mp hc)

/-- Starting the traversal at `G.componentPerm c₀` reaches `c₀` at step $n - 1$. -/
theorem IsKnot.traversalIndex_componentPerm_self (hG : G.IsKnot) (c₀ : Fin n) :
    hG.traversalIndex (G.componentPerm c₀) c₀ = n - 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero hG.ne_zero
  rw [hG.traversalIndex_eq_iff (Nat.sub_lt hn Nat.one_pos), ← Equiv.Perm.mul_apply, ← pow_succ,
    Nat.sub_add_cancel hn, hG.componentPerm_pow_self, Equiv.Perm.one_apply]

/-- Advancing `c₀` to `G.componentPerm c₀` decreases `hG.traversalIndex` of `c ≠ c₀` by $1$. -/
theorem IsKnot.traversalIndex_componentPerm_of_ne (hG : G.IsKnot) {c₀ c : Fin n} (hc : c ≠ c₀) :
    hG.traversalIndex (G.componentPerm c₀) c = hG.traversalIndex c₀ c - 1 := by
  have hpos := hG.traversalIndex_pos_of_ne hc
  rw [hG.traversalIndex_eq_iff ((Nat.sub_le _ 1).trans_lt (hG.traversalIndex_lt c₀ c)),
    ← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hpos, hG.pow_traversalIndex_apply]

/-- For `c ≠ c₀`, the traversal index from `c₀` is one more than from `G.componentPerm c₀`. -/
theorem IsKnot.traversalIndex_eq_traversalIndex_componentPerm_add_one (hG : G.IsKnot)
    {c₀ c : Fin n} (hc : c ≠ c₀) :
    hG.traversalIndex c₀ c = hG.traversalIndex (G.componentPerm c₀) c + 1 := by
  have := hG.traversalIndex_pos_of_ne hc; rw [hG.traversalIndex_componentPerm_of_ne hc]; omega

end TraversalIndex

/-! ### Pass-time shift and base-column independence -/

section Basepoint

variable {G : GridDiagram n}

private theorem visitEquiv_eq_of_strictMono (hG : G.IsKnot) (c₀ : Fin n)
    (ψ : Fin (2 * G.crossings.card) ≃ G.crossings × Bool)
    (hψ : StrictMono fun j ↦ hG.visitTime c₀ (ψ j)) :
    hG.visitEquiv c₀ = ψ := by
  have hrange : range (hG.visitTime c₀ ∘ hG.visitEquiv c₀) = range (hG.visitTime c₀ ∘ ψ) := by
    rw [(hG.visitEquiv c₀).surjective.range_comp, ψ.surjective.range_comp]
  have hfun := ((hG.strictMono_visitTime_visitEquiv c₀).range_inj_of_wellFoundedLT hψ).1 hrange
  exact Equiv.ext fun j ↦ hG.visitTime_injective c₀ (congrFun hfun j)

private theorem exists_fst_ofLex_lt_iff {N : ℕ} {f : Fin N → ℕ ×ₗ ℕ} (hf : StrictMono f)
    (b : ℕ) : ∃ k ≤ N, ∀ i : Fin N, (ofLex (f i)).1 < b ↔ (i : ℕ) < k := by
  have hlt (t : ℕ ×ₗ ℕ) : (ofLex t).1 < b ↔ t < toLex (b, 0) := by simp [Prod.Lex.lt_iff]
  rcases ((IsLowerSet.Iio (toLex (b, 0))).preimage hf.monotone).eq_univ_or_Iio with h | ⟨a, h⟩
  · exact ⟨N, le_rfl, fun i ↦ (hlt _).trans (iff_of_true (h.symm ▸ mem_univ i : i ∈ _) i.isLt)⟩
  · exact ⟨a, a.isLt.le, fun i ↦ (hlt _).trans ((Set.ext_iff.1 h i).trans Fin.lt_def)⟩

private theorem val_finRotate_pow_of_lt {N : ℕ} (k : ℕ) (x : Fin N) (h : (x : ℕ) + k < N) :
    ((finRotate N ^ k) x : ℕ) = x + k := by
  rw [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt h]

private theorem val_finRotate_pow_of_le {N : ℕ} (k : ℕ) (hkN : k ≤ N) (x : Fin N)
    (h : N ≤ (x : ℕ) + k) : ((finRotate N ^ k) x : ℕ) = x + k - N := by
  have := x.isLt
  rw [Fin.coe_finRotate_pow, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

/-- Every crossing pass on an $n \times n$ knot grid occurs on a segment of index below $2n$. -/
theorem IsKnot.fst_ofLex_visitTime_lt (hG : G.IsKnot) (c₀ : Fin n) (v : G.crossings × Bool) :
    (ofLex (hG.visitTime c₀ v)).1 < 2 * n := by
  rcases v with ⟨p, _ | _⟩
  · have := hG.traversalIndex_lt c₀ (G.O.transpose p.1.2)
    simp only [IsKnot.visitTime_false, ofLex_toLex]; omega
  · have := hG.traversalIndex_lt c₀ p.1.1
    simp only [IsKnot.visitTime_true, ofLex_toLex]; omega

/-- The intra-segment distance component of `hG.visitTime` is independent of `c₀`. -/
theorem IsKnot.snd_ofLex_visitTime_eq (hG : G.IsKnot) (c₀ c₁ : Fin n) (v : G.crossings × Bool) :
    (ofLex (hG.visitTime c₁ v)).2 = (ofLex (hG.visitTime c₀ v)).2 := by
  rcases v with ⟨p, _ | _⟩ <;> simp

/-- Passes on segments $0$ and $1$ from `c₀` move to segments $2(n - 1)$ and $2(n - 1) + 1$ with
identical intra-segment distance when `c₀` advances to `G.componentPerm c₀`. -/
theorem IsKnot.visitTime_componentPerm_of_lt_two (hG : G.IsKnot) (c₀ : Fin n)
    {v : G.crossings × Bool} (hv : (ofLex (hG.visitTime c₀ v)).1 < 2) :
    hG.visitTime (G.componentPerm c₀) v =
      toLex ((ofLex (hG.visitTime c₀ v)).1 + 2 * (n - 1), (ofLex (hG.visitTime c₀ v)).2) := by
  rcases v with ⟨p, _ | _⟩
  · simp only [IsKnot.visitTime_false, ofLex_toLex] at hv ⊢
    have hc : G.O.transpose p.1.2 = c₀ := hG.traversalIndex_eq_zero_iff.mp (by omega)
    rw [hc, hG.traversalIndex_componentPerm_self, hG.traversalIndex_self]
    exact congrArg toLex (Prod.ext (by omega) rfl)
  · simp only [IsKnot.visitTime_true, ofLex_toLex] at hv ⊢
    have hc : p.1.1 = c₀ := hG.traversalIndex_eq_zero_iff.mp (by omega)
    rw [hc, hG.traversalIndex_componentPerm_self, hG.traversalIndex_self]
    exact congrArg toLex (Prod.ext (by omega) rfl)

/-- Passes on segments of index at least $2$ from `c₀` decrease their segment index by $2$ and
retain their intra-segment distance when `c₀` advances to `G.componentPerm c₀`. -/
theorem IsKnot.visitTime_componentPerm_of_two_le (hG : G.IsKnot) (c₀ : Fin n)
    {v : G.crossings × Bool} (hv : 2 ≤ (ofLex (hG.visitTime c₀ v)).1) :
    hG.visitTime (G.componentPerm c₀) v =
      toLex ((ofLex (hG.visitTime c₀ v)).1 - 2, (ofLex (hG.visitTime c₀ v)).2) := by
  rcases v with ⟨p, _ | _⟩
  · simp only [IsKnot.visitTime_false, ofLex_toLex] at hv ⊢
    have hne : G.O.transpose p.1.2 ≠ c₀ := by rintro rfl; rw [hG.traversalIndex_self] at hv; omega
    rw [hG.traversalIndex_componentPerm_of_ne hne]
    exact congrArg toLex (Prod.ext (by omega) rfl)
  · simp only [IsKnot.visitTime_true, ofLex_toLex] at hv ⊢
    have hne : p.1.1 ≠ c₀ := by rintro rfl; rw [hG.traversalIndex_self] at hv; omega
    rw [hG.traversalIndex_componentPerm_of_ne hne]
    exact congrArg toLex (Prod.ext (by omega) rfl)

private def shiftLexTime (n : ℕ) (t : ℕ ×ₗ ℕ) : ℕ ×ₗ ℕ :=
  toLex (if (ofLex t).1 < 2 then (ofLex t).1 + 2 * (n - 1) else (ofLex t).1 - 2, (ofLex t).2)

private theorem visitTime_componentPerm_eq_shiftLexTime (hG : G.IsKnot) (c₀ : Fin n)
    (v : G.crossings × Bool) :
    hG.visitTime (G.componentPerm c₀) v = shiftLexTime n (hG.visitTime c₀ v) := by
  dsimp only [shiftLexTime]; split_ifs with h
  · exact hG.visitTime_componentPerm_of_lt_two c₀ h
  · exact hG.visitTime_componentPerm_of_two_le c₀ (Nat.le_of_not_lt h)

private theorem strictMono_shiftLexTime_finRotate_pow {N k n : ℕ} {τ : Fin N → ℕ ×ₗ ℕ}
    (hτ : StrictMono τ) (hτn : ∀ i, (ofLex (τ i)).1 < 2 * n) (hkN : k ≤ N)
    (hk : ∀ i, (ofLex (τ i)).1 < 2 ↔ (i : ℕ) < k) :
    StrictMono fun j ↦ shiftLexTime n (τ ((finRotate N ^ k) j)) := by
  intro j j' hjj'
  have hj := j.isLt; have hj' := j'.isLt; have hlt : (j : ℕ) < j' := hjj'
  have hn := hτn ((finRotate N ^ k) j); have hn' := hτn ((finRotate N ^ k) j')
  simp only [shiftLexTime, Prod.Lex.lt_iff, ofLex_toLex]
  by_cases h₁ : (j : ℕ) + k < N <;> by_cases h₂ : (j' : ℕ) + k < N
  · have e₁ := val_finRotate_pow_of_lt k j h₁; have e₂ := val_finRotate_pow_of_lt k j' h₂
    have hk₁ : ¬ (ofLex (τ ((finRotate N ^ k) j))).1 < 2 := by rw [hk]; omega
    have hk₂ : ¬ (ofLex (τ ((finRotate N ^ k) j'))).1 < 2 := by rw [hk]; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk₁), ite_eq_right_iff.mpr (fun h ↦ absurd h hk₂)]
    have hrot : (finRotate N ^ k) j < (finRotate N ^ k) j' := Fin.lt_def.2 (by omega)
    rcases Prod.Lex.lt_iff.mp (hτ hrot) with hv | ⟨hv₁, hv₂⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega, hv₂⟩
  · have e₁ := val_finRotate_pow_of_lt k j h₁
    have e₂ := val_finRotate_pow_of_le k hkN j' (by omega)
    have hk₁ : ¬ (ofLex (τ ((finRotate N ^ k) j))).1 < 2 := by rw [hk]; omega
    have hk₂ : (ofLex (τ ((finRotate N ^ k) j'))).1 < 2 := by rw [hk]; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk₁), ite_eq_left_iff.mpr (fun h ↦ absurd hk₂ h)]
    exact .inl (by omega)
  · omega
  · have e₁ := val_finRotate_pow_of_le k hkN j (by omega)
    have e₂ := val_finRotate_pow_of_le k hkN j' (by omega)
    have hk₁ : (ofLex (τ ((finRotate N ^ k) j))).1 < 2 := by rw [hk]; omega
    have hk₂ : (ofLex (τ ((finRotate N ^ k) j'))).1 < 2 := by rw [hk]; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk₁ h), ite_eq_left_iff.mpr (fun h ↦ absurd hk₂ h)]
    have hrot : (finRotate N ^ k) j < (finRotate N ^ k) j' := Fin.lt_def.2 (by omega)
    rcases Prod.Lex.lt_iff.mp (hτ hrot) with hv | ⟨hv₁, hv₂⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega, hv₂⟩

/-- Advancing `c₀` to `G.componentPerm c₀` shifts `hG.visitEquiv` cyclically by a power of
`finRotate (2 * G.crossings.card)`. -/
theorem IsKnot.exists_visitEquiv_componentPerm (hG : G.IsKnot) (c₀ : Fin n) :
    ∃ k : ℕ, ∀ j : Fin (2 * G.crossings.card),
      hG.visitEquiv (G.componentPerm c₀) j =
        hG.visitEquiv c₀ ((finRotate (2 * G.crossings.card) ^ k) j) := by
  obtain ⟨k, hkN, hk⟩ := exists_fst_ofLex_lt_iff (hG.strictMono_visitTime_visitEquiv c₀) 2
  let ψ := (finRotate (2 * G.crossings.card) ^ k).trans (hG.visitEquiv c₀)
  have hψ : StrictMono fun j ↦ hG.visitTime (G.componentPerm c₀) (ψ j) := by
    simpa only [ψ, Equiv.trans_apply, visitTime_componentPerm_eq_shiftLexTime] using
      strictMono_shiftLexTime_finRotate_pow (hG.strictMono_visitTime_visitEquiv c₀)
        (fun i ↦ hG.fst_ofLex_visitTime_lt c₀ (hG.visitEquiv c₀ i)) hkN hk
  exact ⟨k, fun j ↦ congrArg (fun e ↦ e j) (visitEquiv_eq_of_strictMono hG _ ψ hψ)⟩

private theorem relabel_rotateBasepoint_pow {m : ℕ} (D : BasedOrientedGaussCode m)
    (e : Equiv.Perm (Fin m)) (k : ℕ) :
    ((BasedOrientedGaussCode.rotateBasepoint m ^ k) D).relabel e =
      (BasedOrientedGaussCode.rotateBasepoint m ^ k) (D.relabel e) := by
  induction k generalizing D with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      BasedOrientedGaussCode.relabel_rotateBasepoint, ih]

/-- Advancing `c₀` by one step of `G.componentPerm` rotates `hG.gaussCode c₀` forward by `k`
visits and relabels its crossings. -/
theorem IsKnot.exists_gaussCode_componentPerm_eq_relabel_rotateBasepoint_pow
    (hG : G.IsKnot) (c₀ : Fin n) :
    ∃ (k : ℕ) (e : Equiv.Perm (Fin G.crossings.card)),
      hG.gaussCode (G.componentPerm c₀) =
        ((BasedOrientedGaussCode.rotateBasepoint G.crossings.card ^ k)
          (hG.gaussCode c₀)).relabel e := by
  obtain ⟨k, hve⟩ := hG.exists_visitEquiv_componentPerm c₀
  set D := (BasedOrientedGaussCode.rotateBasepoint G.crossings.card ^ k) (hG.gaussCode c₀)
  set E := hG.gaussCode (G.componentPerm c₀)
  have hvisit (i j : Fin (2 * G.crossings.card)) :
      D.visit i = D.visit j ↔ E.visit i = E.visit j := by
    simp only [D, E, BasedOrientedGaussCode.visit_rotateBasepoint_pow,
      IsKnot.gaussCode_visit_eq_visit_iff, hve]
  have hover : D.over = E.over := funext fun i ↦ by
    simp only [D, E, BasedOrientedGaussCode.over_rotateBasepoint_pow, IsKnot.gaussCode_over, hve]
  have hsign (i : Fin (2 * G.crossings.card)) :
      D.over i = true → D.sign (D.visit i) = E.sign (E.visit i) := by
    simp only [D, E, BasedOrientedGaussCode.sign_rotateBasepoint_pow,
      BasedOrientedGaussCode.visit_rotateBasepoint_pow, IsKnot.gaussCode_sign_visit, hve,
      imp_true_iff]
  have ⟨e, he⟩ := BasedOrientedGaussCode.exists_relabel_eq_of_visit_eq_visit_iff hvisit hover hsign
  exact ⟨k, e, he.symm⟩

/-- For any two starting columns `c₀, c₁ : Fin n` of a knot grid diagram, `hG.gaussCode c₁` is
obtained from `hG.gaussCode c₀` by a forward basepoint rotation and a crossing relabeling. -/
theorem IsKnot.exists_gaussCode_eq_relabel_rotateBasepoint_pow (hG : G.IsKnot) (c₀ c₁ : Fin n) :
    ∃ (k : ℕ) (e : Equiv.Perm (Fin G.crossings.card)),
      hG.gaussCode c₁ =
        ((BasedOrientedGaussCode.rotateBasepoint G.crossings.card ^ k)
          (hG.gaussCode c₀)).relabel e := by
  suffices ∀ t : ℕ, ∃ (k : ℕ) (e : Equiv.Perm (Fin G.crossings.card)),
      hG.gaussCode ((G.componentPerm ^ t) c₀) =
        ((BasedOrientedGaussCode.rotateBasepoint G.crossings.card ^ k)
          (hG.gaussCode c₀)).relabel e by
    obtain ⟨t, rfl⟩ := hG.exists_pow_componentPerm_apply_eq c₀ c₁; exact this t
  intro t; induction t with
  | zero => exact ⟨0, Equiv.refl _, by simp⟩
  | succ t ih =>
    obtain ⟨k₁, e₁, h₁⟩ := ih
    obtain ⟨k₂, e₂, h₂⟩ :=
      hG.exists_gaussCode_componentPerm_eq_relabel_rotateBasepoint_pow ((G.componentPerm ^ t) c₀)
    refine ⟨k₂ + k₁, e₁.trans e₂, ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, h₂, h₁, ← relabel_rotateBasepoint_pow,
      BasedOrientedGaussCode.relabel_relabel, ← Equiv.Perm.mul_apply, ← pow_add]

/-- Forgetting the basepoint makes `(hG.gaussCode c₀).forgetBasepoint` independent of `c₀` up to
crossing relabeling. -/
theorem IsKnot.exists_forgetBasepoint_gaussCode_eq_relabel (hG : G.IsKnot) (c₀ c₁ : Fin n) :
    ∃ e : Equiv.Perm (Fin G.crossings.card),
      (hG.gaussCode c₁).forgetBasepoint = (hG.gaussCode c₀).forgetBasepoint.relabel e := by
  obtain ⟨k, e, h⟩ := hG.exists_gaussCode_eq_relabel_rotateBasepoint_pow c₀ c₁
  exact ⟨e, by rw [h, ← OrientedGaussCode.relabel_forgetBasepoint,
    BasedOrientedGaussCode.forgetBasepoint_rotateBasepoint_pow]⟩

/-- The oriented planar-diagram codes read from any two starting columns of a knot grid differ only
by a relabeling of half-edges and crossings. -/
theorem IsKnot.exists_toOrientedPDCode_gaussCode_eq_relabel (hG : G.IsKnot) (c₀ c₁ : Fin n) :
    ∃ (half : Equiv.Perm (Fin (4 * G.crossings.card)))
      (cross : Equiv.Perm (Fin G.crossings.card)),
      (hG.gaussCode c₁).toOrientedPDCode =
        (hG.gaussCode c₀).toOrientedPDCode.relabel half cross := by
  obtain ⟨e, he⟩ := hG.exists_forgetBasepoint_gaussCode_eq_relabel c₀ c₁
  rw [OrientedGaussCode.relabel_forgetBasepoint] at he
  obtain ⟨half, hpd⟩ :=
    BasedOrientedGaussCode.exists_toOrientedPDCode_eq_relabel_of_forgetBasepoint_eq he.symm
  refine ⟨half, e, ?_⟩
  rw [hpd, BasedOrientedGaussCode.toOrientedPDCode_relabel, OrientedPDCode.relabel_relabel,
    Equiv.refl_trans, Equiv.trans_refl]

/-- The oriented planar-diagram codes read from any two starting columns of a knot grid are
Reidemeister equivalent. -/
theorem IsKnot.reidemeisterEquiv_toOrientedPDCode_gaussCode (hG : G.IsKnot) (c₀ c₁ : Fin n) :
    OrientedPDCode.ReidemeisterEquiv
      (hG.gaussCode c₀).toOrientedPDCode (hG.gaussCode c₁).toOrientedPDCode := by
  obtain ⟨e, he⟩ := hG.exists_forgetBasepoint_gaussCode_eq_relabel c₁ c₀
  exact BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_of_forgetBasepoint_eq_relabel he

/-- The Jones polynomial of `(hG.gaussCode c₀).toOrientedPDCode` does not depend on `c₀`. -/
theorem IsKnot.jonesPolynomial_toOrientedPDCode_gaussCode_eq (hG : G.IsKnot) (c₀ c₁ : Fin n) :
    (hG.gaussCode c₀).toOrientedPDCode.jonesPolynomial =
      (hG.gaussCode c₁).toOrientedPDCode.jonesPolynomial :=
  (hG.reidemeisterEquiv_toOrientedPDCode_gaussCode c₀ c₁).jonesPolynomial_eq

/-- The writhe-normalized Kauffman bracket of `(hG.gaussCode c₀).toOrientedPDCode` over any
commutative ring does not depend on `c₀`. -/
theorem IsKnot.normalizedKauffmanBracket_toOrientedPDCode_gaussCode_eq {R : Type*} [CommRing R]
    (hG : G.IsKnot) (c₀ c₁ : Fin n) (a : Rˣ) :
    (hG.gaussCode c₀).toOrientedPDCode.normalizedKauffmanBracket a =
      (hG.gaussCode c₁).toOrientedPDCode.normalizedKauffmanBracket a :=
  (hG.reidemeisterEquiv_toOrientedPDCode_gaussCode c₀ c₁).normalizedKauffmanBracket_eq a

/-- The writhe of `hG.gaussCode c₀` does not depend on `c₀`. -/
theorem IsKnot.writhe_gaussCode_eq (hG : G.IsKnot) (c₀ c₁ : Fin n) :
    (hG.gaussCode c₀).writhe = (hG.gaussCode c₁).writhe := by
  rw [hG.writhe_gaussCode c₀, hG.writhe_gaussCode c₁]

/-- The Seifert-state loop count of `(hG.gaussCode c₀).toOrientedPDCode` does not depend on `c₀`. -/
theorem IsKnot.stateLoopCount_seifertState_toOrientedPDCode_gaussCode_eq
    (hG : G.IsKnot) (c₀ c₁ : Fin n) :
    (hG.gaussCode c₀).toOrientedPDCode.stateLoopCount
        (hG.gaussCode c₀).toOrientedPDCode.seifertState =
      (hG.gaussCode c₁).toOrientedPDCode.stateLoopCount
        (hG.gaussCode c₁).toOrientedPDCode.seifertState := by
  obtain ⟨half, cross, h⟩ := hG.exists_toOrientedPDCode_gaussCode_eq_relabel c₀ c₁
  rw [h, OrientedPDCode.seifertState_relabel, OrientedPDCode.relabel_toPDCode,
    PDCode.stateLoopCount_relabel, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- The number of Seifert circles of `(hG.gaussCode c₀).toOrientedPDCode` does not depend on
`c₀`. -/
theorem IsKnot.card_seifertCircle_toOrientedPDCode_gaussCode_eq (hG : G.IsKnot) (c₀ c₁ : Fin n) :
    Fintype.card (hG.gaussCode c₀).toOrientedPDCode.SeifertCircle =
      Fintype.card (hG.gaussCode c₁).toOrientedPDCode.SeifertCircle := by
  simp only [PDCode.card_resolvedCircle,
    hG.stateLoopCount_seifertState_toOrientedPDCode_gaussCode_eq c₀ c₁]

end Basepoint

/-! ### Reflection, half-turn rotation, and marking-swap symmetries -/

section SymmetryHelpers

variable {G : GridDiagram n}

private theorem rev_mem_uIoo_rev {a b x : Fin n} : x.rev ∈ uIoo a.rev b.rev ↔ x ∈ uIoo a b := by
  simp only [mem_uIoo, Fin.rev_lt_rev]; tauto

private theorem dist_rev_eq (a b : Fin n) :
    max (a.rev : ℕ) b.rev - min (a.rev : ℕ) b.rev = max (a : ℕ) b - min (a : ℕ) b := by
  have := a.isLt; have := b.isLt; simp only [Fin.val_rev]; omega

private theorem dist_lt_dist_swap_of_mem_uIoo {a b x y : Fin n}
    (hx : x ∈ uIoo a b) (hy : y ∈ uIoo a b)
    (hlt : max (b : ℕ) x - min (b : ℕ) x < max (b : ℕ) y - min (b : ℕ) y) :
    max (a : ℕ) y - min (a : ℕ) y < max (a : ℕ) x - min (a : ℕ) x := by
  simp only [mem_uIoo, Fin.lt_def] at hx hy; omega

private theorem lt_iff_not_lt_of_ne {a b : Fin n} (h : a ≠ b) : a < b ↔ ¬ b < a := by
  rw [Ne, Fin.ext_iff] at h; simp only [Fin.lt_def]; omega

private theorem units_eq_neg_iff {u v : ℤˣ} : u = -v ↔ (u = 1 ↔ v = -1) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide

private theorem units_eq_iff_eq_one {u v : ℤˣ} : u = v ↔ (u = 1 ↔ v = 1) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide

private theorem conj_pow_apply (κ g : Equiv.Perm (Fin n)) (t : ℕ) (x : Fin n) :
    ((κ * g * κ⁻¹) ^ t) (κ x) = κ ((g ^ t) x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; simp

private theorem inv_pow_apply_of_pow_eq_one {α : Type*} {g : Equiv.Perm α} {m : ℕ}
    (hg : g ^ m = 1) {a b : ℕ} (hab : a + b = m) (x : α) :
    (g⁻¹ ^ a) x = (g ^ b) x := by
  have hmul : g⁻¹ ^ a * g ^ a = 1 := inv_pow g a ▸ inv_mul_cancel (g ^ a)
  calc
    (g⁻¹ ^ a) x = (g⁻¹ ^ a) ((g ^ m) x) := by rw [hg, Equiv.Perm.one_apply]
    _ = (g⁻¹ ^ a * g ^ a) ((g ^ b) x) := by
          rw [← hab, pow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    _ = (g ^ b) x := by rw [hmul, Equiv.Perm.one_apply]

private theorem sigma_mk_gaussCode_eq_mirror_of_visitTime_eq {G G' : GridDiagram n}
    (hG : G.IsKnot) (hG' : G'.IsKnot) (c₀ c₀' : Fin n) (φ : G.crossings ≃ G'.crossings)
    (hvt : ∀ (p : G.crossings) (b : Bool), hG'.visitTime c₀' (φ p, b) = hG.visitTime c₀ (p, b))
    (hsign : ∀ p : G.crossings, G'.crossingSign (φ p) = -G.crossingSign p) :
    (⟨_, hG'.gaussCode c₀'⟩ : Σ m, BasedOrientedGaussCode m) = ⟨_, (hG.gaussCode c₀).mirror⟩ := by
  have hm : G.crossings.card = G'.crossings.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr φ
  have h2 : 2 * G.crossings.card = 2 * G'.crossings.card := congrArg (2 * ·) hm
  let ψ : Fin (2 * G'.crossings.card) ≃ G'.crossings × Bool :=
    (finCongr h2.symm).trans ((hG.visitEquiv c₀).trans (φ.prodCongr (Equiv.refl Bool)))
  have hvt' (v : G.crossings × Bool) : hG'.visitTime c₀' (φ v.1, v.2) = hG.visitTime c₀ v :=
    hvt v.1 v.2
  have hψ : StrictMono fun j ↦ hG'.visitTime c₀' (ψ j) := fun j₁ j₂ hj ↦ by
    simp only [ψ, Equiv.trans_apply, finCongr_apply, Equiv.prodCongr_apply, Prod.map_apply',
      Equiv.refl_apply, hvt']
    exact hG.strictMono_visitTime_visitEquiv c₀ (Fin.cast_strictMono h2.symm hj)
  have hve (i : Fin (2 * G.crossings.card)) :
      hG'.visitEquiv c₀' (Fin.cast h2 i) = (φ (hG.visitEquiv c₀ i).1, (hG.visitEquiv c₀ i).2) := by
    have := congrArg (fun e ↦ e (Fin.cast h2 i)) (visitEquiv_eq_of_strictMono hG' c₀' ψ hψ)
    simpa only [ψ, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
      Equiv.prodCongr_apply, Prod.map_apply', Equiv.refl_apply] using this
  symm
  refine BasedOrientedGaussCode.sigma_mk_eq_of_visit_lt_visit_iff hm (fun i j ↦ ?_)
    (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [BasedOrientedGaussCode.visit_mirror, IsKnot.gaussCode_visit_lt_visit_iff,
      IsKnot.visitEquiv_gaussCode_partner, hve, hvt]
  · simp only [BasedOrientedGaussCode.over_mirror, IsKnot.gaussCode_over, hve]
  · simp only [BasedOrientedGaussCode.sign_mirror, BasedOrientedGaussCode.visit_mirror,
      IsKnot.gaussCode_sign_visit, hve, hsign, imp_true_iff]

/-- Row relabeling by any permutation `ρ` leaves every column traversal index unchanged. -/
@[simp] theorem IsKnot.traversalIndex_relabelRows (hG : G.IsKnot)
    (ρ : Equiv.Perm (Fin n)) (c₀ c : Fin n) :
    ((G.isKnot_relabelRows ρ).2 hG).traversalIndex c₀ c = hG.traversalIndex c₀ c := by
  apply (((G.isKnot_relabelRows ρ).2 hG).traversalIndex_eq_iff (hG.traversalIndex_lt c₀ c)).mpr
  rw [G.componentPerm_relabelRows, hG.pow_traversalIndex_apply]

/-- Column relabeling by any permutation `κ` transports column traversal indices along `κ`. -/
@[simp] theorem IsKnot.traversalIndex_relabelColumns (hG : G.IsKnot)
    (κ : Equiv.Perm (Fin n)) (c₀ c : Fin n) :
    ((G.isKnot_relabelColumns κ).2 hG).traversalIndex (κ c₀) (κ c) = hG.traversalIndex c₀ c := by
  apply (((G.isKnot_relabelColumns κ).2 hG).traversalIndex_eq_iff (hG.traversalIndex_lt c₀ c)).mpr
  rw [G.componentPerm_relabelColumns, conj_pow_apply, hG.pow_traversalIndex_apply]

end SymmetryHelpers

/-! ### Row reflection (vertical mirror) -/

section RowReflection

variable {G : GridDiagram n}

/-- A square `(c, r)` is a crossing of `G.relabelRows Fin.revPerm` iff `(c, Fin.rev r)` is a
crossing of `G`. -/
@[simp] theorem isCrossing_relabelRows_revPerm (G : GridDiagram n) (p : Fin n × Fin n) :
    (G.relabelRows Fin.revPerm).IsCrossing p ↔ G.IsCrossing (p.1, p.2.rev) := by
  rcases p with ⟨c, r⟩; rw [isCrossing_iff, isCrossing_iff]
  simp only [relabelRows_O, relabelRows_X, GridState.relabelRows_apply,
    GridState.relabelRows_transpose, GridState.relabelColumns_apply, Fin.revPerm_apply,
    Fin.revPerm_symm]
  rw [← rev_mem_uIoo_rev (x := r.rev), Fin.rev_rev]

/-- Reversing rows maps the crossing set of `G` by `(c, r) ↦ (c, Fin.rev r)`. -/
theorem crossings_relabelRows_revPerm (G : GridDiagram n) : (G.relabelRows Fin.revPerm).crossings =
      G.crossings.map ((Equiv.refl (Fin n)).prodCongr Fin.revPerm).toEmbedding := by
  ext ⟨c, r⟩; simp [Finset.mem_map_equiv]

/-- Row reflection preserves the number of crossings of a grid diagram. -/
@[simp] theorem card_crossings_relabelRows_revPerm (G : GridDiagram n) :
    (G.relabelRows Fin.revPerm).crossings.card = G.crossings.card := by
  rw [crossings_relabelRows_revPerm, Finset.card_map]

/-- Explicit bijection `(c, r) ↦ (c, Fin.rev r)` between `G.crossings` and
`(G.relabelRows Fin.revPerm).crossings`. -/
def crossingsRelabelRowsRevPermEquiv (G : GridDiagram n) :
    G.crossings ≃ (G.relabelRows Fin.revPerm).crossings where
  toFun p := ⟨(p.1.1, p.1.2.rev),
    (G.relabelRows Fin.revPerm).mem_crossings.mpr (by simpa using G.mem_crossings.mp p.2)⟩
  invFun p := ⟨(p.1.1, p.1.2.rev),
    G.mem_crossings.mpr (by simpa using (G.relabelRows Fin.revPerm).mem_crossings.mp p.2)⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Underlying square of `crossingsRelabelRowsRevPermEquiv`. -/
@[simp] theorem coe_crossingsRelabelRowsRevPermEquiv (G : GridDiagram n) (p : G.crossings) :
    (G.crossingsRelabelRowsRevPermEquiv p : Fin n × Fin n) = (p.1.1, p.1.2.rev) := (rfl)

/-- Underlying square of `crossingsRelabelRowsRevPermEquiv.symm`. -/
@[simp] theorem coe_crossingsRelabelRowsRevPermEquiv_symm (G : GridDiagram n)
    (p : (G.relabelRows Fin.revPerm).crossings) :
    (G.crossingsRelabelRowsRevPermEquiv.symm p : Fin n × Fin n) = (p.1.1, p.1.2.rev) := (rfl)

/-- Row reflection negates the crossing sign at the row-reflected square. -/
@[simp] theorem crossingSign_relabelRows_revPerm (G : GridDiagram n) (p : Fin n × Fin n) :
    (G.relabelRows Fin.revPerm).crossingSign p = -G.crossingSign (p.1, p.2.rev) := by
  rcases p with ⟨c, r⟩
  rw [units_eq_neg_iff, crossingSign_eq_one_iff, crossingSign_eq_neg_one_iff]
  simp only [relabelRows_O, relabelRows_X, GridState.relabelRows_apply,
    GridState.relabelRows_transpose, GridState.relabelColumns_apply, Fin.revPerm_apply,
    Fin.revPerm_symm, Fin.rev_lt_rev]
  rw [lt_iff_not_lt_of_ne (G.disjoint c)]; tauto

/-- Row reflection preserves the pass time of every crossing pass from `c₀`. -/
@[simp] theorem IsKnot.visitTime_relabelRows_revPerm (hG : G.IsKnot)
    (c₀ : Fin n) (p : G.crossings) (b : Bool) :
    ((G.isKnot_relabelRows Fin.revPerm).2 hG).visitTime c₀
        (G.crossingsRelabelRowsRevPermEquiv p, b) =
      hG.visitTime c₀ (p, b) := by
  cases b
  · simp only [IsKnot.visitTime_false, coe_crossingsRelabelRowsRevPermEquiv, relabelRows_O,
      GridState.relabelRows_transpose, GridState.relabelColumns_apply, Fin.revPerm_symm,
      Fin.revPerm_apply, Fin.rev_rev, hG.traversalIndex_relabelRows]
  · simp only [IsKnot.visitTime_true, coe_crossingsRelabelRowsRevPermEquiv, relabelRows_X,
      GridState.relabelRows_apply, Fin.revPerm_apply, hG.traversalIndex_relabelRows, dist_rev_eq]

/-- Relabeling the rows of a knot grid diagram by `Fin.revPerm` yields the mirror based oriented
Gauss code from the same starting column `c₀`. -/
theorem IsKnot.sigma_mk_gaussCode_relabelRows_revPerm (hG : G.IsKnot) (c₀ : Fin n) :
    (⟨_, ((G.isKnot_relabelRows Fin.revPerm).2 hG).gaussCode c₀⟩ :
        Σ m, BasedOrientedGaussCode m) =
      ⟨_, (hG.gaussCode c₀).mirror⟩ :=
  sigma_mk_gaussCode_eq_mirror_of_visitTime_eq hG ((G.isKnot_relabelRows Fin.revPerm).2 hG)
    c₀ c₀ G.crossingsRelabelRowsRevPermEquiv (hG.visitTime_relabelRows_revPerm c₀)
    (fun p ↦ by simp)

/-- Row reflection negates the writhe of the Gauss code of a knot grid. -/
@[simp] theorem IsKnot.writhe_gaussCode_relabelRows_revPerm (hG : G.IsKnot) (c₀ : Fin n) :
    (((G.isKnot_relabelRows Fin.revPerm).2 hG).gaussCode c₀).writhe =
      -(hG.gaussCode c₀).writhe := by
  simpa using congrArg (fun x : Σ m, BasedOrientedGaussCode m ↦ x.2.writhe)
    (hG.sigma_mk_gaussCode_relabelRows_revPerm c₀)

end RowReflection

/-! ### Column reflection and coordinate half-turn rotation -/

section ColumnReflectionAndRotation

variable {G : GridDiagram n}

/-- A square `(c, r)` is a crossing of `G.relabelColumns Fin.revPerm` iff `(Fin.rev c, r)` is a
crossing of `G`. -/
@[simp] theorem isCrossing_relabelColumns_revPerm (G : GridDiagram n) (p : Fin n × Fin n) :
    (G.relabelColumns Fin.revPerm).IsCrossing p ↔ G.IsCrossing (p.1.rev, p.2) := by
  rcases p with ⟨c, r⟩; rw [isCrossing_iff, isCrossing_iff]
  simp only [relabelColumns_O, relabelColumns_X, GridState.relabelColumns_apply,
    GridState.relabelColumns_transpose, GridState.relabelRows_apply, Fin.revPerm_apply,
    Fin.revPerm_symm]
  rw [← rev_mem_uIoo_rev (x := c.rev), Fin.rev_rev]

/-- Reversing columns maps the crossing set of `G` by `(c, r) ↦ (Fin.rev c, r)`. -/
theorem crossings_relabelColumns_revPerm (G : GridDiagram n) :
    (G.relabelColumns Fin.revPerm).crossings =
      G.crossings.map (Fin.revPerm.prodCongr (Equiv.refl (Fin n))).toEmbedding := by
  ext ⟨c, r⟩; simp [Finset.mem_map_equiv]

/-- Column reflection preserves the number of crossings of a grid diagram. -/
@[simp] theorem card_crossings_relabelColumns_revPerm (G : GridDiagram n) :
    (G.relabelColumns Fin.revPerm).crossings.card = G.crossings.card := by
  rw [crossings_relabelColumns_revPerm, Finset.card_map]

/-- Explicit bijection `(c, r) ↦ (Fin.rev c, r)` between `G.crossings` and
`(G.relabelColumns Fin.revPerm).crossings`. -/
def crossingsRelabelColumnsRevPermEquiv (G : GridDiagram n) :
    G.crossings ≃ (G.relabelColumns Fin.revPerm).crossings where
  toFun p := ⟨(p.1.1.rev, p.1.2),
    (G.relabelColumns Fin.revPerm).mem_crossings.mpr (by simpa using G.mem_crossings.mp p.2)⟩
  invFun p := ⟨(p.1.1.rev, p.1.2),
    G.mem_crossings.mpr (by simpa using (G.relabelColumns Fin.revPerm).mem_crossings.mp p.2)⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Underlying square of `crossingsRelabelColumnsRevPermEquiv`. -/
@[simp] theorem coe_crossingsRelabelColumnsRevPermEquiv (G : GridDiagram n) (p : G.crossings) :
    (G.crossingsRelabelColumnsRevPermEquiv p : Fin n × Fin n) = (p.1.1.rev, p.1.2) := (rfl)

/-- Underlying square of `crossingsRelabelColumnsRevPermEquiv.symm`. -/
@[simp] theorem coe_crossingsRelabelColumnsRevPermEquiv_symm (G : GridDiagram n)
    (p : (G.relabelColumns Fin.revPerm).crossings) :
    (G.crossingsRelabelColumnsRevPermEquiv.symm p : Fin n × Fin n) = (p.1.1.rev, p.1.2) := (rfl)

/-- Column reflection negates the crossing sign at the column-reflected square. -/
@[simp] theorem crossingSign_relabelColumns_revPerm (G : GridDiagram n) (p : Fin n × Fin n) :
    (G.relabelColumns Fin.revPerm).crossingSign p = -G.crossingSign (p.1.rev, p.2) := by
  rcases p with ⟨c, r⟩
  have hdisj : G.O.transpose r ≠ G.X.transpose r := G.transpose.disjoint r
  rw [units_eq_neg_iff, crossingSign_eq_one_iff, crossingSign_eq_neg_one_iff]
  simp only [relabelColumns_O, relabelColumns_X, GridState.relabelColumns_apply,
    GridState.relabelColumns_transpose, GridState.relabelRows_apply, Fin.revPerm_apply,
    Fin.revPerm_symm, Fin.rev_lt_rev]
  rw [lt_iff_not_lt_of_ne hdisj]; tauto

/-- Column reflection preserves column traversal indices between reversed columns. -/
@[simp] theorem IsKnot.traversalIndex_relabelColumns_revPerm (hG : G.IsKnot) (c₀ c : Fin n) :
    ((G.isKnot_relabelColumns Fin.revPerm).2 hG).traversalIndex (Fin.rev c₀) (Fin.rev c) =
      hG.traversalIndex c₀ c :=
  hG.traversalIndex_relabelColumns Fin.revPerm c₀ c

/-- Column reflection preserves pass times when read from `Fin.rev c₀`. -/
@[simp] theorem IsKnot.visitTime_relabelColumns_revPerm (hG : G.IsKnot)
    (c₀ : Fin n) (p : G.crossings) (b : Bool) :
    ((G.isKnot_relabelColumns Fin.revPerm).2 hG).visitTime (Fin.rev c₀)
        (G.crossingsRelabelColumnsRevPermEquiv p, b) =
      hG.visitTime c₀ (p, b) := by
  cases b
  · simp only [IsKnot.visitTime_false, coe_crossingsRelabelColumnsRevPermEquiv, relabelColumns_O,
      GridState.relabelColumns_transpose, GridState.relabelRows_apply, Fin.revPerm_apply,
      hG.traversalIndex_relabelColumns_revPerm, dist_rev_eq]
  · simp only [IsKnot.visitTime_true, coe_crossingsRelabelColumnsRevPermEquiv, relabelColumns_X,
      GridState.relabelColumns_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev,
      hG.traversalIndex_relabelColumns_revPerm]

/-- Relabeling the columns of a knot grid diagram by `Fin.revPerm` yields the mirror based oriented
Gauss code when read from the reflected starting column `Fin.rev c₀`. -/
theorem IsKnot.sigma_mk_gaussCode_relabelColumns_revPerm (hG : G.IsKnot) (c₀ : Fin n) :
    (⟨_, ((G.isKnot_relabelColumns Fin.revPerm).2 hG).gaussCode (Fin.rev c₀)⟩ :
        Σ m, BasedOrientedGaussCode m) =
      ⟨_, (hG.gaussCode c₀).mirror⟩ :=
  sigma_mk_gaussCode_eq_mirror_of_visitTime_eq hG ((G.isKnot_relabelColumns Fin.revPerm).2 hG)
    c₀ (Fin.rev c₀) G.crossingsRelabelColumnsRevPermEquiv
    (hG.visitTime_relabelColumns_revPerm c₀) (fun p ↦ by simp)

/-- Column reflection negates the writhe of the Gauss code of a knot grid from any base column. -/
@[simp] theorem IsKnot.writhe_gaussCode_relabelColumns_revPerm (hG : G.IsKnot) (c₀ : Fin n) :
    (((G.isKnot_relabelColumns Fin.revPerm).2 hG).gaussCode c₀).writhe =
      -(hG.gaussCode c₀).writhe := by
  rw [((G.isKnot_relabelColumns Fin.revPerm).2 hG).writhe_gaussCode_eq c₀ (Fin.rev c₀)]
  simpa using congrArg (fun x : Σ m, BasedOrientedGaussCode m ↦ x.2.writhe)
    (hG.sigma_mk_gaussCode_relabelColumns_revPerm c₀)

private theorem rotate_eq_relabelRows_relabelColumns (G : GridDiagram n) :
    G.rotate = (G.relabelColumns Fin.revPerm).relabelRows Fin.revPerm := by ext c <;> simp

private theorem sigma_mk_gaussCode_congr {G₁ G₂ : GridDiagram n} (h : G₁ = G₂)
    (h₁ : G₁.IsKnot) (h₂ : G₂.IsKnot) (c : Fin n) :
    (⟨_, h₁.gaussCode c⟩ : Σ m, BasedOrientedGaussCode m) = ⟨_, h₂.gaussCode c⟩ := by
  subst h; rfl

/-- A square `(c, r)` is a crossing of `G.rotate` iff `(Fin.rev c, Fin.rev r)` is one of `G`. -/
@[simp] theorem isCrossing_rotate (G : GridDiagram n) (p : Fin n × Fin n) :
    G.rotate.IsCrossing p ↔ G.IsCrossing (p.1.rev, p.2.rev) := by
  rw [rotate_eq_relabelRows_relabelColumns, isCrossing_relabelRows_revPerm,
    isCrossing_relabelColumns_revPerm]

/-- Coordinate half-turn rotation maps `G.crossings` by `(c, r) ↦ (Fin.rev c, Fin.rev r)`. -/
theorem crossings_rotate (G : GridDiagram n) :
    G.rotate.crossings = G.crossings.map (Fin.revPerm.prodCongr Fin.revPerm).toEmbedding := by
  ext ⟨c, r⟩; simp [Finset.mem_map_equiv]

/-- Coordinate half-turn rotation preserves the crossing count of a grid diagram. -/
@[simp] theorem card_crossings_rotate (G : GridDiagram n) :
    G.rotate.crossings.card = G.crossings.card := by
  rw [crossings_rotate, Finset.card_map]

/-- Coordinate half-turn rotation preserves crossing signs at reversed coordinates. -/
@[simp] theorem crossingSign_rotate (G : GridDiagram n) (p : Fin n × Fin n) :
    G.rotate.crossingSign p = G.crossingSign (p.1.rev, p.2.rev) := by
  rw [rotate_eq_relabelRows_relabelColumns, crossingSign_relabelRows_revPerm,
    crossingSign_relabelColumns_revPerm, neg_neg]

/-- Coordinate half-turn rotation `G.rotate` leaves the based oriented Gauss code literally
unchanged when read from `Fin.rev c₀`. -/
theorem IsKnot.sigma_mk_gaussCode_rotate (hG : G.IsKnot) (c₀ : Fin n) :
    (⟨_, (G.isKnot_rotate.2 hG).gaussCode (Fin.rev c₀)⟩ : Σ m, BasedOrientedGaussCode m) =
      ⟨_, hG.gaussCode c₀⟩ := by
  rw [sigma_mk_gaussCode_congr (rotate_eq_relabelRows_relabelColumns G) (G.isKnot_rotate.2 hG)
      (((G.relabelColumns Fin.revPerm).isKnot_relabelRows Fin.revPerm).2
        ((G.isKnot_relabelColumns Fin.revPerm).2 hG)) (Fin.rev c₀),
    IsKnot.sigma_mk_gaussCode_relabelRows_revPerm]
  simpa using congrArg (fun x : Σ m, BasedOrientedGaussCode m ↦
      (⟨x.1, x.2.mirror⟩ : Σ m, BasedOrientedGaussCode m))
    (hG.sigma_mk_gaussCode_relabelColumns_revPerm c₀)

/-- Coordinate half-turn rotation preserves the Gauss-code writhe from any base column. -/
@[simp] theorem IsKnot.writhe_gaussCode_rotate (hG : G.IsKnot) (c₀ : Fin n) :
    ((G.isKnot_rotate.2 hG).gaussCode c₀).writhe = (hG.gaussCode c₀).writhe := by
  rw [(G.isKnot_rotate.2 hG).writhe_gaussCode_eq c₀ (Fin.rev c₀)]
  simpa using congrArg (fun x : Σ m, BasedOrientedGaussCode m ↦ x.2.writhe)
    (hG.sigma_mk_gaussCode_rotate c₀)

/-- For any starting columns `c₀, c₁ : Fin n`, the oriented planar-diagram code of `G.rotate` from
`c₀` is Reidemeister equivalent to that of `G` from `c₁`. -/
theorem IsKnot.reidemeisterEquiv_toOrientedPDCode_gaussCode_rotate {G : GridDiagram n}
    (hG : G.IsKnot) (c₀ c₁ : Fin n) :
    OrientedPDCode.ReidemeisterEquiv
      ((G.isKnot_rotate.2 hG).gaussCode c₀).toOrientedPDCode
      (hG.gaussCode c₁).toOrientedPDCode :=
  ((G.isKnot_rotate.2 hG).reidemeisterEquiv_toOrientedPDCode_gaussCode c₀ (Fin.rev c₁)).trans
    (BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_of_sigma_eq
      (hG.sigma_mk_gaussCode_rotate c₁))

end ColumnReflectionAndRotation

/-! ### Marking exchange and right-handed trefoil grid witness -/

section SwapMarkingsAndTrefoil

variable {G : GridDiagram n}

/-- Exchanging $O$- and $X$-markings preserves the crossing predicate at every grid square. -/
@[simp] theorem isCrossing_swapMarkings (G : GridDiagram n) (p : Fin n × Fin n) :
    G.swapMarkings.IsCrossing p ↔ G.IsCrossing p := by
  rw [isCrossing_iff, isCrossing_iff, swapMarkings_O, swapMarkings_X,
    uIoo_comm (G.X p.1) (G.O p.1), uIoo_comm (G.X.transpose p.2) (G.O.transpose p.2)]

/-- Exchanging $O$- and $X$-markings leaves the crossing set unchanged. -/
@[simp] theorem crossings_swapMarkings (G : GridDiagram n) :
    G.swapMarkings.crossings = G.crossings := by ext p; simp

/-- Exchanging $O$- and $X$-markings preserves the sign of every grid crossing. -/
@[simp] theorem crossingSign_swapMarkings (G : GridDiagram n) (p : Fin n × Fin n) :
    G.swapMarkings.crossingSign p = G.crossingSign p := by
  have hdisj : G.O.transpose p.2 ≠ G.X.transpose p.2 := G.transpose.disjoint p.2
  rw [units_eq_iff_eq_one, crossingSign_eq_one_iff, crossingSign_eq_one_iff, swapMarkings_O,
    swapMarkings_X, lt_iff_not_lt_of_ne (G.disjoint p.1), lt_iff_not_lt_of_ne hdisj, not_iff_not]

/-- Away from `c₀`, exchanging markings complements the column traversal index in `n`. -/
theorem IsKnot.traversalIndex_swapMarkings_of_ne (hG : G.IsKnot) {c₀ c : Fin n} (hc : c ≠ c₀) :
    (G.isKnot_swapMarkings.2 hG).traversalIndex c₀ c = n - hG.traversalIndex c₀ c := by
  have ht_pos := hG.traversalIndex_pos_of_ne hc
  have ht_lt := hG.traversalIndex_lt c₀ c
  apply ((G.isKnot_swapMarkings.2 hG).traversalIndex_eq_iff (by omega)).mpr
  rw [G.componentPerm_swapMarkings,
    inv_pow_apply_of_pow_eq_one hG.componentPerm_pow_self (Nat.sub_add_cancel ht_lt.le),
    hG.pow_traversalIndex_apply]

/-- For every row `r : Fin n`, the horizontal segment in row `r` of `G.swapMarkings` has column
traversal index `n - 1 - hG.traversalIndex c₀ (G.O.transpose r)`. -/
theorem IsKnot.traversalIndex_swapMarkings_O_transpose (hG : G.IsKnot) (c₀ r : Fin n) :
    (G.isKnot_swapMarkings.2 hG).traversalIndex c₀ (G.swapMarkings.O.transpose r) =
      n - 1 - hG.traversalIndex c₀ (G.O.transpose r) := by
  have hn : 0 < n := Nat.pos_of_ne_zero hG.ne_zero
  set s := hG.traversalIndex c₀ (G.O.transpose r)
  have hs_lt : s < n := hG.traversalIndex_lt c₀ (G.O.transpose r)
  rw [show G.swapMarkings.O.transpose r = G.componentPerm (G.O.transpose r) by
    rw [swapMarkings_O, G.componentPerm_apply, G.O.apply_transpose_apply]]
  apply ((G.isKnot_swapMarkings.2 hG).traversalIndex_eq_iff (by omega)).mpr
  rw [G.componentPerm_swapMarkings,
    inv_pow_apply_of_pow_eq_one hG.componentPerm_pow_self (show n - 1 - s + (s + 1) = n by omega),
    pow_succ', Equiv.Perm.mul_apply, hG.pow_traversalIndex_apply]

private def crossingsSwapMarkingsEquiv (G : GridDiagram n) :
    G.crossings ≃ G.swapMarkings.crossings where
  toFun p := ⟨p.1, G.swapMarkings.mem_crossings.mpr ((G.isCrossing_swapMarkings p.1).mpr
    (G.mem_crossings.mp p.2))⟩
  invFun p := ⟨p.1, G.mem_crossings.mpr ((G.isCrossing_swapMarkings p.1).mp
    (G.swapMarkings.mem_crossings.mp p.2))⟩
  left_inv p := Subtype.ext (refl p.1)
  right_inv p := Subtype.ext (refl p.1)

private theorem coe_crossingsSwapMarkingsEquiv (G : GridDiagram n) (p : G.crossings) :
    (crossingsSwapMarkingsEquiv G p : Fin n × Fin n) = p.1 := rfl

private theorem fst_ofLex_visitTime_swapMarkings (hG : G.IsKnot)
    (c₀ : Fin n) (v : G.crossings × Bool) :
    (ofLex ((G.isKnot_swapMarkings.2 hG).visitTime c₀
      (crossingsSwapMarkingsEquiv G v.1, v.2))).1 =
      if (ofLex (hG.visitTime c₀ v)).1 = 0 then 0
      else 2 * n - (ofLex (hG.visitTime c₀ v)).1 := by
  rcases v with ⟨p, _ | _⟩
  · have hs := hG.traversalIndex_lt c₀ (G.O.transpose p.1.2)
    simp only [IsKnot.visitTime_false, ofLex_toLex, coe_crossingsSwapMarkingsEquiv,
      hG.traversalIndex_swapMarkings_O_transpose]; split_ifs <;> omega
  · have ht := hG.traversalIndex_lt c₀ p.1.1
    simp only [IsKnot.visitTime_true, ofLex_toLex, coe_crossingsSwapMarkingsEquiv]
    by_cases hc : p.1.1 = c₀
    · rw [hc, (G.isKnot_swapMarkings.2 hG).traversalIndex_self, hG.traversalIndex_self]; simp
    · have hpos := hG.traversalIndex_pos_of_ne hc
      rw [hG.traversalIndex_swapMarkings_of_ne hc]; split_ifs <;> omega

private theorem visitTime_swapMarkings_lt_of_gt (hG : G.IsKnot) (c₀ : Fin n)
    {v₁ v₂ : G.crossings × Bool} (hlt : hG.visitTime c₀ v₁ < hG.visitTime c₀ v₂)
    (h0 : ((ofLex (hG.visitTime c₀ v₁)).1 = 0) ↔ ((ofLex (hG.visitTime c₀ v₂)).1 = 0)) :
    (G.isKnot_swapMarkings.2 hG).visitTime c₀ (crossingsSwapMarkingsEquiv G v₂.1, v₂.2) <
      (G.isKnot_swapMarkings.2 hG).visitTime c₀ (crossingsSwapMarkingsEquiv G v₁.1, v₁.2) := by
  have hlt₁ := hG.fst_ofLex_visitTime_lt c₀ v₁; have hlt₂ := hG.fst_ofLex_visitTime_lt c₀ v₂
  rw [Prod.Lex.lt_iff] at hlt ⊢
  have hf₁ := fst_ofLex_visitTime_swapMarkings hG c₀ v₁
  have hf₂ := fst_ofLex_visitTime_swapMarkings hG c₀ v₂
  rcases hlt with hseg | ⟨hseg, hdist⟩
  · left; rw [hf₁, hf₂]; split_ifs at * <;> omega
  · right; refine ⟨by rw [hf₁, hf₂, hseg], ?_⟩
    rcases v₁ with ⟨⟨⟨c₁, r₁⟩, hp₁⟩, b₁⟩; rcases v₂ with ⟨⟨⟨c₂, r₂⟩, hp₂⟩, b₂⟩
    have hc₁ := G.isCrossing_iff.mp (G.mem_crossings.mp hp₁)
    have hc₂ := G.isCrossing_iff.mp (G.mem_crossings.mp hp₂)
    cases b₁ <;> cases b₂
    · simp only [IsKnot.visitTime_false, ofLex_toLex, coe_crossingsSwapMarkingsEquiv,
        swapMarkings_O] at hseg hdist ⊢
      have hrow : G.O.transpose r₁ = G.O.transpose r₂ := hG.traversalIndex_injective c₀ (by omega)
      obtain rfl : r₁ = r₂ := by
        rw [← G.O.apply_transpose_apply r₁, hrow, G.O.apply_transpose_apply]
      exact dist_lt_dist_swap_of_mem_uIoo (uIoo_comm (G.O.transpose r₁) (G.X.transpose r₁) ▸ hc₁.2)
        (uIoo_comm (G.O.transpose r₁) (G.X.transpose r₁) ▸ hc₂.2) hdist
    · simp only [IsKnot.visitTime_false, IsKnot.visitTime_true, ofLex_toLex] at hseg; omega
    · simp only [IsKnot.visitTime_false, IsKnot.visitTime_true, ofLex_toLex] at hseg; omega
    · simp only [IsKnot.visitTime_true, ofLex_toLex, coe_crossingsSwapMarkingsEquiv,
        swapMarkings_X] at hseg hdist ⊢
      obtain rfl : c₁ = c₂ := hG.traversalIndex_injective c₀ (by omega)
      exact dist_lt_dist_swap_of_mem_uIoo hc₁.1 hc₂.1 hdist

/-- Exchanging the $O$- and $X$-markings of a knot grid diagram reverses the orientation of its
based oriented Gauss code up to a forward basepoint rotation and a crossing relabeling. -/
theorem IsKnot.exists_sigma_mk_gaussCode_swapMarkings_eq (hG : G.IsKnot) (c₀ : Fin n) :
    ∃ (k : ℕ) (e : Equiv.Perm (Fin G.crossings.card)),
      (⟨_, (G.isKnot_swapMarkings.2 hG).gaussCode c₀⟩ : Σ m, BasedOrientedGaussCode m) =
        ⟨_, ((BasedOrientedGaussCode.rotateBasepoint G.crossings.card ^ k)
          (hG.gaussCode c₀).reverse).relabel e⟩ := by
  set hG' := G.isKnot_swapMarkings.2 hG
  set N := 2 * G.crossings.card
  have hm : G.crossings.card = G.swapMarkings.crossings.card := G.crossings_swapMarkings.symm ▸ rfl
  have h2 : N = 2 * G.swapMarkings.crossings.card := congrArg (2 * ·) hm
  obtain ⟨k₀, hk₀N, hk₀_lt⟩ := exists_fst_ofLex_lt_iff (hG.strictMono_visitTime_visitEquiv c₀) 1
  have hk₀ (i : Fin N) : (ofLex (hG.visitTime c₀ (hG.visitEquiv c₀ i))).1 = 0 ↔ (i : ℕ) < k₀ :=
    Nat.lt_one_iff.symm.trans (hk₀_lt i)
  set k := N - k₀
  set σ : Equiv.Perm (Fin N) := (finRotate N ^ k).trans Fin.revPerm
  let ψ : Fin (2 * G.swapMarkings.crossings.card) ≃ G.swapMarkings.crossings × Bool :=
    (finCongr h2.symm).trans (σ.trans
      ((hG.visitEquiv c₀).trans ((crossingsSwapMarkingsEquiv G).prodCongr (Equiv.refl Bool))))
  have hσ_lt (x : Fin N) (hx : (x : ℕ) < k₀) : (σ x : ℕ) = k₀ - 1 - x := by
    have := x.isLt
    simp only [σ, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev,
      val_finRotate_pow_of_lt k x (show (x : ℕ) + k < N by omega)]; omega
  have hσ_ge (x : Fin N) (hx : k₀ ≤ (x : ℕ)) : (σ x : ℕ) = N - 1 - ((x : ℕ) - k₀) := by
    have := x.isLt
    simp only [σ, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev,
      val_finRotate_pow_of_le k (Nat.sub_le N k₀) x (show N ≤ (x : ℕ) + k by omega)]; omega
  have hψ : StrictMono fun j ↦ hG'.visitTime c₀ (ψ j) := fun j₁ j₂ hj ↦ by
    set x₁ : Fin N := Fin.cast h2.symm j₁; set x₂ : Fin N := Fin.cast h2.symm j₂
    have hx : (x₁ : ℕ) < x₂ := Fin.cast_strictMono h2.symm hj
    have hx₁_lt := x₁.isLt; have hx₂_lt := x₂.isLt
    change hG'.visitTime c₀ (crossingsSwapMarkingsEquiv G (hG.visitEquiv c₀ (σ x₁)).1,
        (hG.visitEquiv c₀ (σ x₁)).2) <
      hG'.visitTime c₀ (crossingsSwapMarkingsEquiv G (hG.visitEquiv c₀ (σ x₂)).1,
        (hG.visitEquiv c₀ (σ x₂)).2)
    by_cases h₁ : (x₁ : ℕ) < k₀ <;> by_cases h₂ : (x₂ : ℕ) < k₀
    · have e₁ := hσ_lt x₁ h₁; have e₂ := hσ_lt x₂ h₂
      refine visitTime_swapMarkings_lt_of_gt hG c₀
        (hG.strictMono_visitTime_visitEquiv c₀ (a := σ x₂) (b := σ x₁) (Fin.lt_def.2 (by omega))) ?_
      rw [hk₀, hk₀]; exact iff_of_true (by omega) (by omega)
    · have e₁ := hσ_lt x₁ h₁; have e₂ := hσ_ge x₂ (by omega)
      rw [Prod.Lex.lt_iff]; left
      rw [fst_ofLex_visitTime_swapMarkings hG, fst_ofLex_visitTime_swapMarkings hG]
      have hz₁ : (ofLex (hG.visitTime c₀ (hG.visitEquiv c₀ (σ x₁)))).1 = 0 :=
        (hk₀ (σ x₁)).2 (by omega)
      have hz₂ : (ofLex (hG.visitTime c₀ (hG.visitEquiv c₀ (σ x₂)))).1 ≠ 0 := by rw [Ne, hk₀]; omega
      have hlt_2n := hG.fst_ofLex_visitTime_lt c₀ (hG.visitEquiv c₀ (σ x₂))
      split_ifs; omega
    · omega
    · have e₁ := hσ_ge x₁ (by omega); have e₂ := hσ_ge x₂ (by omega)
      refine visitTime_swapMarkings_lt_of_gt hG c₀
        (hG.strictMono_visitTime_visitEquiv c₀ (a := σ x₂) (b := σ x₁) (Fin.lt_def.2 (by omega))) ?_
      rw [hk₀, hk₀]; exact iff_of_false (by omega) (by omega)
  have hve (i : Fin N) :
      hG'.visitEquiv c₀ (Fin.cast h2 i) =
        (crossingsSwapMarkingsEquiv G (hG.visitEquiv c₀ (σ i)).1, (hG.visitEquiv c₀ (σ i)).2) := by
    have := congrArg (fun e ↦ e (Fin.cast h2 i)) (visitEquiv_eq_of_strictMono hG' c₀ ψ hψ)
    simpa only [ψ, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
      Equiv.prodCongr_apply, Prod.map_apply', Equiv.refl_apply] using this
  refine ⟨k, ?_⟩
  set D := (BasedOrientedGaussCode.rotateBasepoint G.crossings.card ^ k) (hG.gaussCode c₀).reverse
  refine BasedOrientedGaussCode.exists_sigma_mk_eq_relabel_of_visit_eq_visit_iff hm
    (fun i j ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [D, N, BasedOrientedGaussCode.visit_rotateBasepoint_pow, σ, Equiv.trans_apply,
      BasedOrientedGaussCode.visit_reverse, IsKnot.gaussCode_visit_eq_visit_iff, hve,
      Equiv.apply_eq_iff_eq, Fin.revPerm_apply]
  · simp only [D, N, BasedOrientedGaussCode.over_rotateBasepoint_pow, σ, Equiv.trans_apply,
      BasedOrientedGaussCode.over_reverse, IsKnot.gaussCode_over, hve, Fin.revPerm_apply]
  · simp only [D, N, BasedOrientedGaussCode.sign_rotateBasepoint_pow,
      BasedOrientedGaussCode.sign_reverse, BasedOrientedGaussCode.visit_rotateBasepoint_pow,
      BasedOrientedGaussCode.visit_reverse, IsKnot.gaussCode_sign_visit, hve,
      coe_crossingsSwapMarkingsEquiv, crossingSign_swapMarkings, σ, Equiv.trans_apply,
      Fin.revPerm_apply, imp_true_iff]

/-- Exchanging markings reverses the unbased oriented Gauss code up to crossing relabeling for any
starting columns `c₀, c₁ : Fin n`. -/
theorem IsKnot.exists_sigma_mk_forgetBasepoint_gaussCode_swapMarkings_eq
    (hG : G.IsKnot) (c₀ c₁ : Fin n) :
    ∃ e : Equiv.Perm (Fin G.crossings.card),
      (⟨_, ((G.isKnot_swapMarkings.2 hG).gaussCode c₁).forgetBasepoint⟩ :
          Σ m, OrientedGaussCode m) =
        ⟨_, (hG.gaussCode c₀).forgetBasepoint.reverse.relabel e⟩ := by
  obtain ⟨e₀, he₀⟩ := hG.exists_forgetBasepoint_gaussCode_eq_relabel c₀ c₁
  obtain ⟨k, e₁, hswap⟩ := hG.exists_sigma_mk_gaussCode_swapMarkings_eq c₁
  refine ⟨e₀.trans e₁, ?_⟩
  have hfb := congrArg (fun x : Σ m, BasedOrientedGaussCode m ↦
    (⟨x.1, x.2.forgetBasepoint⟩ : Σ m, OrientedGaussCode m)) hswap
  simpa only [← OrientedGaussCode.relabel_forgetBasepoint,
    BasedOrientedGaussCode.forgetBasepoint_rotateBasepoint_pow,
    ← OrientedGaussCode.reverse_forgetBasepoint, he₀, OrientedGaussCode.reverse_relabel,
    OrientedGaussCode.relabel_relabel] using hfb

/-- Exchanging markings preserves the writhe of `hG.gaussCode c₀`. -/
@[simp] theorem IsKnot.writhe_gaussCode_swapMarkings (hG : G.IsKnot) (c₀ : Fin n) :
    ((G.isKnot_swapMarkings.2 hG).gaussCode c₀).writhe = (hG.gaussCode c₀).writhe := by
  rw [(G.isKnot_swapMarkings.2 hG).writhe_gaussCode, hG.writhe_gaussCode, crossings_swapMarkings]
  simp only [crossingSign_swapMarkings]

/-- Row-reflecting the standard $5 \times 5$ left-handed trefoil grid `torusLink 1 2` produces a
right-handed trefoil knot grid whose Gauss code has writhe $+3$ from every base column. -/
theorem writhe_gaussCode_relabelRows_revPerm_torusLink_one_two (c₀ : Fin (1 + 1 + (2 + 1))) :
    (((torusLink 1 2).isKnot_relabelRows Fin.revPerm).2 isKnot_torusLink_one_two |>.gaussCode
      c₀).writhe = 3 := by
  rw [isKnot_torusLink_one_two.writhe_gaussCode_relabelRows_revPerm,
    writhe_gaussCode_torusLink_one_two]; norm_num

/-- Column-reflecting the standard $5 \times 5$ left-handed trefoil grid `torusLink 1 2` likewise
produces a right-handed trefoil knot grid whose Gauss code has writhe $+3$ from every base
column. -/
theorem writhe_gaussCode_relabelColumns_revPerm_torusLink_one_two (c₀ : Fin (1 + 1 + (2 + 1))) :
    (((torusLink 1 2).isKnot_relabelColumns Fin.revPerm).2 isKnot_torusLink_one_two |>.gaussCode
      c₀).writhe = 3 := by
  rw [isKnot_torusLink_one_two.writhe_gaussCode_relabelColumns_revPerm,
    writhe_gaussCode_torusLink_one_two]; norm_num

/-- Non-degeneracy and chiral separation witness on $5 \times 5$ knot grids: there exists a
nontrivial knot grid diagram whose row reflection has strictly different Gauss-code writhe across
all choices of starting columns. -/
theorem exists_isKnot_writhe_gaussCode_relabelRows_revPerm_ne :
    ∃ (G : GridDiagram 5) (hG : G.IsKnot), ∀ c₀ c₁ : Fin 5,
      (((G.isKnot_relabelRows Fin.revPerm).2 hG).gaussCode c₀).writhe ≠
        (hG.gaussCode c₁).writhe := by
  refine ⟨torusLink 1 2, isKnot_torusLink_one_two, fun c₀ c₁ ↦ ?_⟩
  rw [writhe_gaussCode_relabelRows_revPerm_torusLink_one_two, writhe_gaussCode_torusLink_one_two]
  decide

end SwapMarkingsAndTrefoil

end TauCeti.GridDiagram
