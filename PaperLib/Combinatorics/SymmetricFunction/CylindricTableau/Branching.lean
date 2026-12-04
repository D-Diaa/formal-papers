module

public import PaperLib.Combinatorics.SymmetricFunction.CylindricTableau.Grothendieck

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Variable-Splitting Branching Recursions for Cylindric Grothendieck Polynomials

Right and left variable-splitting branching recursions for factorial cylindric skew Grothendieck
polynomials `G_{θ / η}(x | t; β)` and Yeliussizov-type modified cylindric skew Grothendieck
polynomials `G_{θ // η}(x | t; β)`.

## Main results

- `PaperLib.CylindricLoop.cylindricGrothendieck_succ_last`: right branching recursion splitting
  `Fin (r + 1)` into `Fin.castSucc` (`Fin r`) and `Fin.last r`.
- `PaperLib.CylindricLoop.modCylindricGrothendieck_succ` and
  `PaperLib.CylindricLoop.modCylindricGrothendieck_succ_explicit`: left branching recursion
  splitting `Fin (r + 1)` into `0` (`Fin 1`) and `Fin.succ` (`Fin r`) as a sum over cylindric
  horizontal strips `μ / η` inside `θ / η`.

## References

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge Univ. Press, 1999,
  DOI `10.1017/cbo9780511609589`.
- A. S. Buch, *A Littlewood–Richardson rule for the K-theory of Grassmannians*, Acta Math. **189**
  (2002), no. 1, 37–78, DOI `10.1007/bf02392644`.
- P. McNamara, *Cylindric skew Schur functions*, Adv. Math. **205** (2006), no. 1, 275–312,
  DOI `10.1016/j.aim.2005.07.011`.
- P. J. McNamara, *Factorial Grothendieck polynomials*, Electron. J. Combin. **13** (2006), no. 1,
  Research Paper 71, DOI `10.37236/1097`.
-/

public section

namespace PaperLib

namespace CylindricLoop

/-! ### Variable-splitting branching recursions -/

section Branching

variable {k m r : ℕ} [NeZero k] {R : Type*} [CommSemiring R]

private def loopChainSuccEquiv (η θ : CylindricLoop k m) (r : ℕ) :
    CylindricLoopChain η θ (r + 1) ≃
      Σ τ : {τ ∈ Finset.Icc η θ | τ.IsCylindricHorizStrip θ},
        CylindricLoopChain η τ.1 r ×
          {ρ ∈ τ.1.rookStripsBelow | η ≤ ρ ∧ ρ.IsCylindricHorizStrip θ} where
  toFun C :=
    let τ := C.tau (Fin.last r).castSucc
    let hτ : τ ∈ (Finset.Icc η θ).filter (fun τ ↦ τ.IsCylindricHorizStrip θ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (C.eta_le_tau_le_theta _), by
        have hh := C.horiz_tau (Fin.last r); rwa [Fin.succ_last, C.tau_last] at hh⟩
    let C' : CylindricLoopChain η τ r :=
      { tau := fun a ↦ C.tau a.castSucc
        rho := fun a ↦ if a = Fin.last r then τ else C.rho a.castSucc
        tau_zero := C.tau_zero
        rho_zero := by
          split_ifs with h
          · rw [show τ = C.tau (Fin.last r).castSucc from rfl, ← h]; exact C.tau_zero
          · exact C.rho_zero
        tau_last := rfl
        rho_last := by simp
        eta_le_rho := fun a ↦ by
          split_ifs
          · exact (C.eta_le_tau_le_theta _).1
          · exact C.eta_le_rho a.castSucc
        rook_strip := fun a ↦ by
          split_ifs with h
          · rw [h]; exact isCylindricRookStrip_refl _
          · exact C.rook_strip _
        horiz_tau := fun a ↦ C.horiz_tau a.castSucc
        horiz_rho := fun a ↦ by
          simp only [(Fin.castSucc_lt_last a).ne, ↓reduceIte]; exact C.horiz_rho a.castSucc }
    let hρ : C.rho (Fin.last r).castSucc ∈
        τ.rookStripsBelow.filter (fun ρ ↦ η ≤ ρ ∧ ρ.IsCylindricHorizStrip θ) :=
      Finset.mem_filter.mpr ⟨mem_rookStripsBelow_iff.mpr (C.rook_strip _), C.eta_le_rho _, by
        have hh := C.horiz_rho (Fin.last r); rwa [Fin.succ_last, C.tau_last] at hh⟩
    ⟨⟨τ, hτ⟩, C', ⟨C.rho (Fin.last r).castSucc, hρ⟩⟩
  invFun := fun ⟨⟨τ, hτ⟩, C', ⟨ρ, hρ⟩⟩ ↦ by
    have hτ' := Finset.mem_filter.mp hτ
    have hρ' := Finset.mem_filter.mp hρ; rw [mem_rookStripsBelow_iff] at hρ'
    exact
      { tau := Fin.snoc (α := fun _ ↦ CylindricLoop k m) C'.tau θ
        rho := fun a ↦
          if h : a = Fin.last (r + 1) then θ
          else if h' : a = (Fin.last r).castSucc then ρ else C'.rho (a.castPred h)
        tau_zero := by simpa using C'.tau_zero
        rho_zero := by
          split_ifs with h1 h2
          · exact absurd h1 (Fin.succ_ne_zero (Fin.last r)).symm
          · have hr0 : r = 0 := by simpa using (congrArg Fin.val h2).symm
            have h0 : (0 : Fin (r + 1)) = Fin.last r := Fin.ext (by simp [hr0])
            have hτ_eq : η = τ := C'.tau_zero.symm.trans ((congrArg C'.tau h0).trans C'.tau_last)
            exact le_antisymm (hρ'.1.le.trans_eq hτ_eq.symm) hρ'.2.1
          · exact C'.rho_zero
        tau_last := by simp
        rho_last := by simp
        eta_le_rho := fun a ↦ by
          split_ifs with h1 h2
          · exact (Finset.mem_Icc.mp hτ'.1).1.trans (Finset.mem_Icc.mp hτ'.1).2
          · exact hρ'.2.1
          · exact C'.eta_le_rho _
        rook_strip := fun a ↦ by
          split_ifs with h1 h2
          · rw [h1, Fin.snoc_last]; exact isCylindricRookStrip_refl θ
          · rw [h2, Fin.snoc_castSucc, C'.tau_last]; exact hρ'.1
          · conv_rhs => rw [← Fin.castSucc_castPred a h1, Fin.snoc_castSucc]
            exact C'.rook_strip _
        horiz_tau := fun a ↦ Fin.lastCases
          (by rw [Fin.snoc_castSucc, C'.tau_last, Fin.succ_last, Fin.snoc_last]; exact hτ'.2)
          (fun b ↦ by rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
                      exact C'.horiz_tau b) a
        horiz_rho := fun a ↦ Fin.lastCases
          (by simp only [(Fin.castSucc_lt_last _).ne, ↓reduceDIte, Fin.succ_last, Fin.snoc_last]
              exact hρ'.2.2)
          (fun b ↦ by
            have hne1 : b.castSucc.castSucc ≠ Fin.last (r + 1) := (Fin.castSucc_lt_last _).ne
            have hne2 : b.castSucc.castSucc ≠ (Fin.last r).castSucc := fun h ↦
              (Fin.castSucc_lt_last b).ne (Fin.castSucc_injective _ h)
            simp only [hne1, hne2, ↓reduceDIte, ← Fin.castSucc_succ, Fin.snoc_castSucc,
              Fin.castPred_castSucc]
            exact C'.horiz_rho b) a }
  left_inv C := CylindricLoopChain.ext
    (funext fun a ↦ Fin.lastCases (by simp [C.tau_last]) (fun _ ↦ by simp) a)
    (funext fun a ↦ Fin.lastCases (by simp [C.rho_last]) (fun b ↦
      Fin.lastCases (by simp [(Fin.castSucc_lt_last _).ne]) (fun c ↦ by
        have hne1 : c.castSucc.castSucc ≠ Fin.last (r + 1) := (Fin.castSucc_lt_last _).ne
        have hne2 : c.castSucc.castSucc ≠ (Fin.last r).castSucc := fun h ↦
          (Fin.castSucc_lt_last c).ne (Fin.castSucc_injective _ h)
        simp [hne1, hne2, (Fin.castSucc_lt_last c).ne]) b) a)
  right_inv := fun ⟨⟨τ, hτ⟩, C', ⟨ρ, hρ⟩⟩ ↦ by
    have h1 : (Fin.snoc (α := fun _ ↦ CylindricLoop k m) C'.tau θ) (Fin.last r).castSucc = τ := by
      rw [Fin.snoc_castSucc, C'.tau_last]
    refine Sigma.ext (Subtype.ext h1) ?_
    have hheq : ∀ {τ₁ τ₂ : {τ ∈ Finset.Icc η θ | τ.IsCylindricHorizStrip θ}} (_ : τ₁ = τ₂)
        (p₁ : CylindricLoopChain η τ₁.1 r ×
          {ρ ∈ τ₁.1.rookStripsBelow | η ≤ ρ ∧ ρ.IsCylindricHorizStrip θ})
        (p₂ : CylindricLoopChain η τ₂.1 r ×
          {ρ ∈ τ₂.1.rookStripsBelow | η ≤ ρ ∧ ρ.IsCylindricHorizStrip θ}),
        (∀ a, p₁.1.tau a = p₂.1.tau a) → (∀ a, p₁.1.rho a = p₂.1.rho a) → p₁.2.1 = p₂.2.1 →
        HEq p₁ p₂ := by
      rintro τ₁ _ rfl ⟨C₁, ⟨ρ₁, _⟩⟩ ⟨C₂, ⟨ρ₂, _⟩⟩ ht hr hρ
      exact heq_of_eq (Prod.ext (CylindricLoopChain.ext (funext ht) (funext hr)) (Subtype.ext hρ))
    refine hheq (Subtype.ext h1) _ _ (fun a ↦ by simp) (fun a ↦ ?_) ?_
    · refine Fin.lastCases ?_ (fun b ↦ ?_) a
      · simp [C'.rho_last, h1]
      · have hne0 : b.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last b).ne
        have hne1 : b.castSucc.castSucc ≠ Fin.last (r + 1) := (Fin.castSucc_lt_last _).ne
        have hne2 : b.castSucc.castSucc ≠ (Fin.last r).castSucc := fun h ↦
          (Fin.castSucc_lt_last b).ne (Fin.castSucc_injective _ h)
        change (if b.castSucc = Fin.last r then _ else _) = C'.rho b.castSucc
        simp only [hne0, hne1, hne2, ↓reduceIte, ↓reduceDIte, Fin.castPred_castSucc]
    · have hne : (Fin.last r).castSucc ≠ Fin.last (r + 1) := (Fin.castSucc_lt_last _).ne
      change (if h : (Fin.last r).castSucc = Fin.last (r + 1) then θ
        else if h' : (Fin.last r).castSucc = (Fin.last r).castSucc then ρ else _) = ρ
      simp only [hne, ↓reduceDIte]

/-- Right branching recursion for `cylindricGrothendieck`, splitting `Fin (r + 1)` into
`Fin r` (`Fin.castSucc`) and `Fin.last r`. -/
theorem cylindricGrothendieck_succ_last (η θ : CylindricLoop k m) (β : R)
    (x : Fin (r + 1) → R) (t : ℤ → R) :
    cylindricGrothendieck η θ β x t =
      ∑ τ ∈ (Finset.Icc η θ).filter (fun τ ↦ τ.IsCylindricHorizStrip θ),
        cylindricGrothendieck η τ β (x ∘ Fin.castSucc) t *
          ∑ ρ ∈ τ.rookStripsBelow.filter (fun ρ ↦ η ≤ ρ ∧ ρ.IsCylindricHorizStrip θ),
            β ^ (ρ.skewCard τ) *
              ∏ b ∈ ρ.skewBoxes θ, fglAdd β (x (Fin.last r)) (t ((r : ℤ) + boxContent b)) := by
  rw [cylindricGrothendieck_eq_sum_loopChain]
  rw [Fintype.sum_equiv (loopChainSuccEquiv η θ r) _ (fun z ↦
    (∏ a : Fin r, β ^ ((z.2.1.rho a.castSucc).skewCard (z.2.1.tau a.castSucc)) *
      ∏ b ∈ (z.2.1.rho a.castSucc).skewBoxes (z.2.1.tau a.succ),
        fglAdd β (x a.castSucc) (t ((a.castSucc : ℤ) + boxContent b))) *
    (β ^ (z.2.2.1.skewCard z.1.1) *
      ∏ b ∈ z.2.2.1.skewBoxes θ, fglAdd β (x (Fin.last r)) (t ((r : ℤ) + boxContent b))))]
  · rw [Fintype.sum_sigma, Finset.univ_eq_attach]
    conv_rhs => rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, Finset.univ_eq_attach]
    conv_rhs => rw [← Finset.sum_attach]
    congr 1
    exact (cylindricGrothendieck_eq_sum_loopChain η τ.1 β (x ∘ Fin.castSucc) t).symm
  · intro C
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hne : a.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last a).ne
      simp [loopChainSuccEquiv, hne]
    · have hlast : (Fin.last r).succ = Fin.last (r + 1) := rfl
      simp [loopChainSuccEquiv, hlast, C.tau_last]

/-! #### Left branching bijection for `modCylindricGrothendieck` -/

private lemma lt_add_card_filter_Ico_iff {l u : ℤ} {P : ℤ → Prop} [DecidablePred P]
    (hdown : ∀ j₁ j₂, l ≤ j₁ → j₁ < j₂ → j₂ < u → P j₂ → P j₁) (j : ℤ)
    (hj1 : l ≤ j) (hj2 : j < u) :
    j < l + ((Finset.Ico l u).filter P).card ↔ P j := by
  set S := (Finset.Ico l u).filter P
  constructor
  · intro hlt; by_contra hnot
    have hsub : S ⊆ Finset.Ico l j := fun x hx ↦ by
      rw [Finset.mem_filter, Finset.mem_Ico] at hx; rw [Finset.mem_Ico]
      refine ⟨hx.1.1, by_contra fun hge ↦ ?_⟩; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hnot hx.2
      · exact hnot (hdown j x hj1 hgt hx.1.2 hx.2)
    have hcard := Finset.card_le_card hsub; rw [Int.card_Ico] at hcard; omega
  · intro hP
    have hsub : Finset.Ico l (j + 1) ⊆ S := fun x hx ↦ by
      rw [Finset.mem_Ico] at hx; rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hx.1, by omega⟩, ?_⟩
      rcases eq_or_lt_of_le (Int.le_of_lt_add_one hx.2) with rfl | hlt
      · exact hP
      · exact hdown x j hx.1 hlt hj2 hP
    have hcard := Finset.card_le_card hsub; rw [Int.card_Ico] at hcard; omega

private def onlyZeroVal {ρ₀ θ : CylindricLoop k m}
    (T : CylindricSetValuedTableau ρ₀ θ (r + 1)) (i : Fin k) : ℤ :=
  ρ₀ i + ((Finset.Ico (ρ₀ i) (θ i)).filter fun j ↦
    ∃ h : (i, j) ∈ ρ₀.skewBoxes θ, T.entry ⟨(i, j), h⟩ = {0}).card

private lemma lt_onlyZeroVal_iff {ρ₀ θ : CylindricLoop k m}
    (T : CylindricSetValuedTableau ρ₀ θ (r + 1)) (i : Fin k) (j : ℤ)
    (h : (i, j) ∈ ρ₀.skewBoxes θ) :
    j < onlyZeroVal T i ↔ T.entry ⟨(i, j), h⟩ = {0} := by
  have hb := mem_skewBoxes_iff.mp h; dsimp only at hb
  unfold onlyZeroVal
  rw [lt_add_card_filter_Ico_iff _ j hb.1 hb.2]
  · exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨h, heq⟩⟩
  · intro j₁ j₂ h1 h12 h2 ⟨h₂, heq⟩
    have hstep : ∀ (x : ℤ) (hx1 : (i, x) ∈ ρ₀.skewBoxes θ) (hx2 : (i, x + 1) ∈ ρ₀.skewBoxes θ),
        T.entry ⟨(i, x + 1), hx2⟩ = {0} → T.entry ⟨(i, x), hx1⟩ = {0} := fun x hx1 hx2 heq2 ↦
      Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨T.nonempty _, fun a ha ↦
        Fin.le_zero_iff.mp (T.row_weak' i x hx1 hx2 a ha 0 (heq2 ▸ Finset.mem_singleton_self 0))⟩
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (Int.add_one_le_of_lt h12))
    have hj2 : j₂ = j₁ + (d : ℤ) + 1 := by omega
    subst hj2
    induction d with
    | zero =>
      have h₁ : (i, j₁) ∈ ρ₀.skewBoxes θ := mem_skewBoxes_iff.mpr (by dsimp only; omega)
      exact ⟨h₁, hstep j₁ h₁ (by simpa using h₂) (by simpa using heq)⟩
    | succ d ih =>
      have hmid : (i, j₁ + (d : ℤ) + 1) ∈ ρ₀.skewBoxes θ :=
        mem_skewBoxes_iff.mpr (by dsimp only; omega)
      have hst : j₁ + ((d + 1 : ℕ) : ℤ) + 1 = (j₁ + (d : ℤ) + 1) + 1 := by push_cast; ring
      have h2' : (i, (j₁ + (d : ℤ) + 1) + 1) ∈ ρ₀.skewBoxes θ := hst ▸ h₂
      have heq' : T.entry ⟨(i, (j₁ + (d : ℤ) + 1) + 1), h2'⟩ = {0} := by
        have : (⟨(i, j₁ + ((d + 1 : ℕ) : ℤ) + 1), h₂⟩ : ρ₀.skewBoxes θ) =
            ⟨(i, (j₁ + (d : ℤ) + 1) + 1), h2'⟩ := Subtype.ext (Prod.ext rfl hst)
        rwa [← this]
      exact ih (by omega) (by omega) hmid (hstep _ hmid h2' heq') (by omega)

private lemma onlyZeroVal_bounds {ρ₀ θ : CylindricLoop k m}
    (T : CylindricSetValuedTableau ρ₀ θ (r + 1)) (i : Fin k) :
    ρ₀ i ≤ onlyZeroVal T i ∧
      onlyZeroVal T i ≤ (CylindricSetValuedTableau.equivLoopChain T).tau 1 i := by
  set σ := (CylindricSetValuedTableau.equivLoopChain T).tau 1
  have hρ₀ : ρ₀ i ≤ onlyZeroVal T i := by unfold onlyZeroVal; omega
  refine ⟨hρ₀, ?_⟩
  by_contra hlt
  push Not at hlt
  have hle_θ : onlyZeroVal T i ≤ θ i := by
    unfold onlyZeroVal
    have hle : ρ₀ i ≤ θ i := T.le i
    have hcard : ((Finset.Ico (ρ₀ i) (θ i)).filter (fun j ↦
        ∃ h : (i, j) ∈ ρ₀.skewBoxes θ, T.entry ⟨(i, j), h⟩ = {0})).card ≤
        (Finset.Ico (ρ₀ i) (θ i)).card := Finset.card_filter_le _ _
    rw [Int.card_Ico] at hcard; omega
  have hσ_ge : ρ₀ i ≤ σ i :=
    ((CylindricSetValuedTableau.equivLoopChain T).eta_le_tau_le_theta 1).1 i
  have hb : (i, σ i) ∈ ρ₀.skewBoxes θ :=
    mem_skewBoxes_iff.mpr (by dsimp only; omega)
  have heq0 := (lt_onlyZeroVal_iff T i (σ i) hb).mp hlt
  have h0in : (0 : Fin (r + 1)) ∈ T.entry ⟨(i, σ i), hb⟩ := by rw [heq0]; simp
  have hmem := (CylindricSetValuedTableau.mem_entry_iff_mem_skewBoxes_equivLoopChain T 0
    ⟨(i, σ i), hb⟩).mp h0in
  rw [mem_skewBoxes_iff] at hmem
  dsimp only at hmem
  have h1 : (0 : Fin (r + 1)).succ = 1 := rfl
  rw [h1] at hmem
  exact lt_irrefl _ hmem.2

private lemma mem_entry_zero_iff {ρ₀ θ : CylindricLoop k m}
    (T : CylindricSetValuedTableau ρ₀ θ (r + 1)) (b : ρ₀.skewBoxes θ) :
    (0 : Fin (r + 1)) ∈ T.entry b ↔
      b.1 ∈ ρ₀.skewBoxes ((CylindricSetValuedTableau.equivLoopChain T).tau 1) := by
  have h := CylindricSetValuedTableau.mem_entry_iff_mem_skewBoxes_equivLoopChain T 0 b
  have h0 : (0 : Fin (r + 1)).castSucc = 0 := rfl
  have h1 : (0 : Fin (r + 1)).succ = 1 := rfl
  rwa [h0, (CylindricSetValuedTableau.equivLoopChain T).rho_zero, h1] at h

private def onlyZeroLoop {ρ₀ θ : CylindricLoop k m}
    (T : CylindricSetValuedTableau ρ₀ θ (r + 1)) : CylindricLoop k m :=
  let σ := (CylindricSetValuedTableau.equivLoopChain T).tau 1
  have hσ_horiz : ρ₀.IsCylindricHorizStrip σ := by
    have h := (CylindricSetValuedTableau.equivLoopChain T).horiz_tau 0
    have h0 : (0 : Fin (r + 1)).castSucc = 0 := rfl
    have h1 : (0 : Fin (r + 1)).succ = 1 := rfl
    rw [h0, (CylindricSetValuedTableau.equivLoopChain T).tau_zero, h1] at h
    exact h
  have hstep : ∀ i : Fin k, (h : i.val + 1 < k) → onlyZeroVal T ⟨i.val + 1, h⟩ ≤ onlyZeroVal T i :=
    fun i h ↦ by
      have h1 := (onlyZeroVal_bounds T ⟨i.val + 1, h⟩).2
      have h2 := (isCylindricHorizStrip_iff.mp hσ_horiz).2 i
      have h3 := (onlyZeroVal_bounds T i).1
      have hcast : ((⟨i.val + 1, h⟩ : Fin k) : ℤ) = (i : ℤ) + 1 := by push_cast; rfl
      dsimp only [σ] at h2
      rw [hcast] at h1
      omega
  ofFin (onlyZeroVal T)
    (fun i j hij ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
      have haux : ∀ n (hn : i.val + n < k), onlyZeroVal T ⟨i.val + n, hn⟩ ≤ onlyZeroVal T i := by
        intro n
        induction n with
        | zero => intro _; exact le_rfl
        | succ n ih => intro hn; exact (hstep ⟨i.val + n, by omega⟩ hn).trans (ih (by omega))
      have hj : j = ⟨i.val + d, by omega⟩ := Fin.ext (by omega)
      rw [hj]; exact haux d (by omega))
    (by
      have h1 := (onlyZeroVal_bounds T ⟨0, NeZero.pos k⟩).2
      have h2 := (isCylindricHorizStrip_iff.mp hσ_horiz).2
        (⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ : Fin k)
      have h3 := (onlyZeroVal_bounds T ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩).1
      have hlast : ((⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ : Fin k) : ℤ) + 1 =
          (0 : ℤ) + k := by have := NeZero.pos k; dsimp only; omega
      have h0 : ((⟨0, NeZero.pos k⟩ : Fin k) : ℤ) = 0 := rfl
      dsimp only [σ] at h2
      rw [hlast, CylindricLoop.periodic] at h2
      rw [h0] at h1; dsimp only at h2 h3; omega)

private lemma onlyZeroLoop_apply {ρ₀ θ : CylindricLoop k m}
    (T : CylindricSetValuedTableau ρ₀ θ (r + 1)) (i : Fin k) :
    onlyZeroLoop T i = onlyZeroVal T i := ofFin_apply_fin _ _ _ i

private lemma mem_onlyZeroLoop_skewBoxes_of_ne_zero {ρ₀ θ : CylindricLoop k m}
    (T : CylindricSetValuedTableau ρ₀ θ (r + 1)) (b : ρ₀.skewBoxes θ)
    {x : Fin (r + 1)} (hx : x ∈ T.entry b) (hne : x ≠ 0) :
    b.1 ∈ (onlyZeroLoop T).skewBoxes θ := by
  rw [mem_skewBoxes_iff]
  have hb0 := mem_skewBoxes_iff.mp b.2
  have hne0 : T.entry b ≠ {0} := fun heq ↦ by rw [heq, Finset.mem_singleton] at hx; exact hne hx
  have hnot := (lt_onlyZeroVal_iff T b.1.1 b.1.2 b.2).not.mpr hne0
  rw [onlyZeroLoop_apply]; omega

private def rhoPrimeLoop {η ρ₀ : CylindricLoop k m} (hρ₀ : ρ₀.IsCylindricRookStrip η)
    (σ : CylindricLoop k m) : CylindricLoop k m where
  toFun i := if σ i = ρ₀ i then η i else ρ₀ i
  antitone' := by
    have hstep : ∀ i : ℤ,
        (if σ (i + 1) = ρ₀ (i + 1) then η (i + 1) else ρ₀ (i + 1)) ≤
          (if σ i = ρ₀ i then η i else ρ₀ i) := fun i ↦ by
      have h1 : η (i + 1) ≤ ρ₀ i := (isCylindricHorizStrip_iff.mp hρ₀.isCylindricHorizStrip).2 i
      have h2 : ρ₀ i ≤ η i := hρ₀.le i
      have h3 : ρ₀ (i + 1) ≤ η (i + 1) := hρ₀.le (i + 1)
      split_ifs <;> omega
    intro i j hij
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hij)
    have hj : j = i + (n : ℤ) := by omega
    subst hj
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show i + ((n + 1 : ℕ) : ℤ) = (i + (n : ℤ)) + 1 by push_cast; ring]
      exact (hstep (i + n)).trans (ih (by omega) (by omega))
  periodic' i := by
    rw [σ.periodic, ρ₀.periodic, η.periodic]
    have hiff : σ i - m = ρ₀ i - m ↔ σ i = ρ₀ i := by omega
    simp only [hiff]; split_ifs <;> rfl

private lemma leftBranch_props {η θ ρ₀ : CylindricLoop k m} (hηθ : η ≤ θ)
    (hρ₀ : ρ₀.IsCylindricRookStrip η) (T : CylindricSetValuedTableau ρ₀ θ (r + 1)) :
    let σ := (CylindricSetValuedTableau.equivLoopChain T).tau 1
    let μ := η ⊔ σ
    let ρ₀' := rhoPrimeLoop hρ₀ σ
    let ρ₁ := onlyZeroLoop T
    η.IsCylindricHorizStrip μ ∧ μ ≤ θ ∧
      ρ₀'.IsCylindricRookStrip η ∧ ρ₀'.IsCylindricHorizStrip μ ∧
      ρ₁.IsCylindricRookStrip μ ∧ ρ₁ ≤ θ ∧
      ρ₀'.skewBoxes μ = ρ₀.skewBoxes σ ∧
      ρ₀' ⊓ ρ₁ = ρ₀ := by
  intro σ μ ρ₀' ρ₁
  let C := CylindricSetValuedTableau.equivLoopChain T
  have hσ_le_θ : σ ≤ θ := (C.eta_le_tau_le_theta 1).2
  have hσ_horiz : ρ₀.IsCylindricHorizStrip σ := by
    have h := C.horiz_tau 0
    have h0 : (0 : Fin (r + 1)).castSucc = 0 := rfl
    have h1 : (0 : Fin (r + 1)).succ = 1 := rfl
    rwa [h0, C.tau_zero, h1] at h
  have hρ₀_le_σ : ρ₀ ≤ σ := (isCylindricHorizStrip_iff.mp hσ_horiz).1
  have hρ₀_le_ρ₁ : ρ₀ ≤ ρ₁ := le_iff_fin.mpr fun i ↦ by
    dsimp only [ρ₁]; rw [onlyZeroLoop_apply]; exact (onlyZeroVal_bounds T i).1
  have hρ₁_le_σ : ρ₁ ≤ σ := le_iff_fin.mpr fun i ↦ by
    dsimp only [ρ₁]; rw [onlyZeroLoop_apply]; exact (onlyZeroVal_bounds T i).2
  have hμ_le_θ : μ ≤ θ := sup_le hηθ hσ_le_θ
  have hμ_horiz_ρ₀ : ρ₀.IsCylindricHorizStrip μ := isCylindricHorizStrip_iff.mpr
    ⟨hρ₀.le.trans le_sup_left, fun i ↦ by
      rw [sup_apply]
      exact max_le ((isCylindricHorizStrip_iff.mp hρ₀.isCylindricHorizStrip).2 i)
        ((isCylindricHorizStrip_iff.mp hσ_horiz).2 i)⟩
  have hη_horiz_μ : η.IsCylindricHorizStrip μ :=
    isCylindricHorizStrip_of_le_of_le hμ_horiz_ρ₀ hρ₀.le le_sup_left le_rfl
  have hρ₀_le_ρ₀' : ρ₀ ≤ ρ₀' := fun i ↦ by
    change ρ₀ i ≤ if σ i = ρ₀ i then η i else ρ₀ i
    split_ifs <;> first | exact le_rfl | exact hρ₀.le i
  have hρ₀'_le_η : ρ₀' ≤ η := fun i ↦ by
    change (if σ i = ρ₀ i then η i else ρ₀ i) ≤ η i
    split_ifs <;> first | exact le_rfl | exact hρ₀.le i
  have hρ₀'_rook : ρ₀'.IsCylindricRookStrip η :=
    isCylindricRookStrip_of_le_of_le hρ₀ hρ₀_le_ρ₀' hρ₀'_le_η le_rfl
  have hρ₀'_horiz_μ : ρ₀'.IsCylindricHorizStrip μ :=
    isCylindricHorizStrip_of_le_of_le hμ_horiz_ρ₀ hρ₀_le_ρ₀' (hρ₀'_le_η.trans le_sup_left) le_rfl
  have hρ₁_rook_μ : ρ₁.IsCylindricRookStrip μ := by
    refine isCylindricRookStrip_iff_fin.mpr fun i ↦ ?_
    refine ⟨(hρ₁_le_σ.trans le_sup_right) i,
      ((isCylindricHorizStrip_iff.mp hμ_horiz_ρ₀).2 i).trans (hρ₀_le_ρ₁ i), ?_⟩
    rw [sup_apply]
    have hρ₀_le_ρ₁_i : ρ₀ i ≤ ρ₁ i := hρ₀_le_ρ₁ i
    have hσ_le_θ_i : σ i ≤ θ i := hσ_le_θ i
    have hη_bd : η i ≤ ρ₁ i + 1 := by have hbd := (isCylindricRookStrip_iff.mp hρ₀).2 i; omega
    refine max_le hη_bd ?_
    by_contra hlt; push Not at hlt
    have hρ₁_eq : ρ₁ i = onlyZeroVal T i := onlyZeroLoop_apply T i
    have hb₁ : (i, ρ₁ i) ∈ ρ₀.skewBoxes θ := mem_skewBoxes_iff.mpr (by dsimp only; omega)
    have hb₂ : (i, ρ₁ i + 1) ∈ ρ₀.skewBoxes θ := mem_skewBoxes_iff.mpr (by dsimp only; omega)
    have hne0 : T.entry ⟨(i, ρ₁ i), hb₁⟩ ≠ {0} := fun heq ↦
      lt_irrefl (ρ₁ i) (hρ₁_eq ▸ (lt_onlyZeroVal_iff T i (ρ₁ i) hb₁).mpr heq)
    obtain ⟨x, hx, hxne⟩ : ∃ x ∈ T.entry ⟨(i, ρ₁ i), hb₁⟩, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne0 (Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨T.nonempty _, hall⟩)
    have h0in : (0 : Fin (r + 1)) ∈ T.entry ⟨(i, ρ₁ i + 1), hb₂⟩ := by
      rw [mem_entry_zero_iff, mem_skewBoxes_iff]; dsimp only; dsimp only [σ] at hlt; omega
    exact hxne (Fin.le_zero_iff.mp (T.row_weak' i (ρ₁ i) hb₁ hb₂ x hx 0 h0in))
  have hboxes : ρ₀'.skewBoxes μ = ρ₀.skewBoxes σ := by
    ext ⟨i, j⟩
    rw [mem_skewBoxes_iff, mem_skewBoxes_iff]; dsimp only
    change (if σ i = ρ₀ i then η i else ρ₀ i) ≤ j ∧ j < max (η i) (σ i) ↔ ρ₀ i ≤ j ∧ j < σ i
    have h1 : ρ₀ i ≤ η i := hρ₀.le i
    have h2 : η i ≤ ρ₀ i + 1 := (isCylindricRookStrip_iff.mp hρ₀).2 i
    have h3 : ρ₀ i ≤ σ i := hρ₀_le_σ i
    split_ifs <;> omega
  have hinf : ρ₀' ⊓ ρ₁ = ρ₀ := by
    refine DFunLike.ext _ _ fun i ↦ ?_
    rw [inf_apply]
    change min (if σ i = ρ₀ i then η i else ρ₀ i) (ρ₁ i) = ρ₀ i
    have h1 : ρ₀ i ≤ η i := hρ₀.le i
    have h2 : ρ₀ i ≤ ρ₁ i := hρ₀_le_ρ₁ i
    have h3 : ρ₁ i ≤ σ i := hρ₁_le_σ i
    split_ifs with heq <;> [rw [heq] at h3; skip] <;> omega
  exact ⟨hη_horiz_μ, hμ_le_θ, hρ₀'_rook, hρ₀'_horiz_μ, hρ₁_rook_μ, hρ₁_le_σ.trans hσ_le_θ,
    hboxes, hinf⟩

private def leftBranchFwdTableau {η θ ρ₀ : CylindricLoop k m} (hηθ : η ≤ θ)
    (hρ₀ : ρ₀.IsCylindricRookStrip η) (T : CylindricSetValuedTableau ρ₀ θ (r + 1)) :
    CylindricSetValuedTableau (onlyZeroLoop T) θ r :=
  have hp := leftBranch_props hηθ hρ₀ T
  have hρ₀_le_ρ₁ : ρ₀ ≤ onlyZeroLoop T := le_of_eq_of_le hp.2.2.2.2.2.2.2.symm inf_le_right
  have hsub : (onlyZeroLoop T).skewBoxes θ ⊆ ρ₀.skewBoxes θ :=
    skewBoxes_subset_skewBoxes hρ₀_le_ρ₁ le_rfl
  { le := hp.2.2.2.2.2.1
    entry := fun b ↦ Finset.univ.filter fun a : Fin r ↦ a.succ ∈ T.entry ⟨b.1, hsub b.2⟩
    nonempty' := fun b ↦ by
      have hb1 := mem_skewBoxes_iff.mp b.2
      have hρ₁_eq : onlyZeroLoop T b.1.1 = onlyZeroVal T b.1.1 := onlyZeroLoop_apply T b.1.1
      have hne0 : T.entry ⟨b.1, hsub b.2⟩ ≠ {0} := fun heq ↦ by
        have hlt := (lt_onlyZeroVal_iff T b.1.1 b.1.2 (hsub b.2)).mpr heq; omega
      obtain ⟨x, hx, hxne⟩ : ∃ x ∈ T.entry ⟨b.1, hsub b.2⟩, x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne0 (Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨T.nonempty _, hall⟩)
      exact ⟨x.pred hxne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩
    row_weak' := fun i j h₁ h₂ a ha c hc ↦ by
      rw [Finset.mem_filter] at ha hc
      exact Fin.succ_le_succ_iff.mp (T.row_weak' i j (hsub h₁) (hsub h₂) a.succ ha.2 c.succ hc.2)
    col_strict' := fun b h₁ h₂ a ha c hc ↦ by
      rw [Finset.mem_filter] at ha hc
      exact Fin.succ_lt_succ_iff.mp (T.col_strict' b (hsub h₁) (hsub h₂) a.succ ha.2 c.succ hc.2) }

omit [NeZero k] in
private lemma leftBranchInv_rook {η μ ρ₀' ρ₁ : CylindricLoop k m}
    (hημ : η.IsCylindricHorizStrip μ) (hρ₀' : ρ₀'.IsCylindricRookStrip η)
    (hρ₁ : ρ₁.IsCylindricRookStrip μ) :
    (ρ₀' ⊓ ρ₁).IsCylindricRookStrip η := by
  have hη_le_μ : η ≤ μ := (isCylindricHorizStrip_iff.mp hημ).1
  refine isCylindricRookStrip_iff.mpr
    ⟨isCylindricHorizStrip_iff.mpr ⟨inf_le_left.trans hρ₀'.le, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [inf_apply]
    exact le_min ((isCylindricHorizStrip_iff.mp hρ₀'.isCylindricHorizStrip).2 i)
      ((hη_le_μ (i + 1)).trans ((isCylindricHorizStrip_iff.mp hρ₁.isCylindricHorizStrip).2 i))
  · rw [inf_apply]
    have h1 : η i ≤ ρ₀' i + 1 := (isCylindricRookStrip_iff.mp hρ₀').2 i
    have h2 : η i ≤ ρ₁ i + 1 := (hη_le_μ i).trans ((isCylindricRookStrip_iff.mp hρ₁).2 i)
    omega

private def leftBranchInvTableau {θ μ ρ₀' ρ₁ : CylindricLoop k m}
    (hμθ : μ ≤ θ) (hρ₀'_horiz : ρ₀'.IsCylindricHorizStrip μ)
    (hρ₁_rook : ρ₁.IsCylindricRookStrip μ) (T' : CylindricSetValuedTableau ρ₁ θ r) :
    CylindricSetValuedTableau (ρ₀' ⊓ ρ₁) θ (r + 1) where
  le := inf_le_right.trans T'.le
  entry b :=
    (if b.1 ∈ ρ₀'.skewBoxes μ then {0} else ∅) ∪
    (if hb : b.1 ∈ ρ₁.skewBoxes θ then (T'.entry ⟨b.1, hb⟩).map (Fin.succEmb r) else ∅)
  nonempty' b := by
    by_cases hb1 : b.1 ∈ ρ₁.skewBoxes θ
    · obtain ⟨a, ha⟩ := T'.nonempty ⟨b.1, hb1⟩
      exact ⟨a.succ, Finset.mem_union_right _
        (by simp only [hb1, ↓reduceDIte, Finset.mem_map]; exact ⟨a, ha, rfl⟩)⟩
    · refine ⟨0, Finset.mem_union_left _ ?_⟩
      have hb0 := mem_skewBoxes_iff.mp b.2; rw [inf_apply] at hb0
      rw [mem_skewBoxes_iff] at hb1
      have hmem : b.1 ∈ ρ₀'.skewBoxes μ := by
        rw [mem_skewBoxes_iff]
        have h1 : ρ₁ b.1.1 ≤ μ b.1.1 := hρ₁_rook.le b.1.1
        have h2 : μ b.1.1 ≤ θ b.1.1 := hμθ b.1.1
        omega
      simp [hmem]
  row_weak' i j h₁ h₂ a ha c hc := by
    simp only [Finset.mem_union] at ha hc
    rcases ha with ha | ha <;> rcases hc with hc | hc
    · split_ifs at ha with h
      · simp only [Finset.mem_singleton] at ha; subst ha; exact Fin.zero_le c
      · exact absurd ha (Finset.notMem_empty _)
    · split_ifs at ha with h
      · simp only [Finset.mem_singleton] at ha; subst ha; exact Fin.zero_le c
      · exact absurd ha (Finset.notMem_empty _)
    · split_ifs at ha with h1 <;> split_ifs at hc with h2
      · exfalso; rw [mem_skewBoxes_iff] at h1 h2; dsimp only at h1 h2
        have hbd : μ i ≤ ρ₁ i + 1 := (isCylindricRookStrip_iff.mp hρ₁_rook).2 i; omega
      all_goals simp_all
    · split_ifs at ha with h1 <;> split_ifs at hc with h2
      · rw [Finset.mem_map] at ha hc
        obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨c', hc', rfl⟩ := hc
        exact Fin.succ_le_succ_iff.mpr (T'.row_weak' i j h1 h2 a' ha' c' hc')
      all_goals simp_all
  col_strict' b h₁ h₂ a ha c hc := by
    simp only [Finset.mem_union] at ha hc
    rcases hc with hc | hc
    · exfalso; split_ifs at hc with h2
      · rw [downBox_mem_skewBoxes_iff] at h2; rw [mem_skewBoxes_iff, inf_apply] at h₁
        have h1' : μ ((b.1 : ℤ) + 1) ≤ ρ₀' b.1 := (isCylindricHorizStrip_iff.mp hρ₀'_horiz).2 b.1
        have h2' : μ ((b.1 : ℤ) + 1) ≤ ρ₁ b.1 :=
          (isCylindricHorizStrip_iff.mp hρ₁_rook.isCylindricHorizStrip).2 b.1
        omega
      · exact absurd hc (Finset.notMem_empty _)
    · split_ifs at hc with h2
      · rw [Finset.mem_map] at hc; obtain ⟨c', hc', rfl⟩ := hc
        rcases ha with ha | ha <;> split_ifs at ha with h1
        · simp only [Finset.mem_singleton] at ha; subst ha; exact Fin.succ_pos c'
        · exact absurd ha (Finset.notMem_empty _)
        · rw [Finset.mem_map] at ha; obtain ⟨a', ha', rfl⟩ := ha
          exact Fin.succ_lt_succ_iff.mpr (T'.col_strict' b h1 h2 a' ha' c' hc')
        · exact absurd ha (Finset.notMem_empty _)
      · exact absurd hc (Finset.notMem_empty _)

private lemma leftBranchInvTableau_entry {θ μ ρ₀' ρ₁ : CylindricLoop k m}
    (hμθ : μ ≤ θ) (hρ₀'_horiz : ρ₀'.IsCylindricHorizStrip μ)
    (hρ₁_rook : ρ₁.IsCylindricRookStrip μ) (T' : CylindricSetValuedTableau ρ₁ θ r)
    (b : (ρ₀' ⊓ ρ₁).skewBoxes θ) :
    (leftBranchInvTableau hμθ hρ₀'_horiz hρ₁_rook T').entry b =
      (if b.1 ∈ ρ₀'.skewBoxes μ then {0} else ∅) ∪
      (if hb : b.1 ∈ ρ₁.skewBoxes θ then (T'.entry ⟨b.1, hb⟩).map (Fin.succEmb r) else ∅) := rfl

private lemma leftBranchFwdTableau_entry {η θ ρ₀ : CylindricLoop k m} (hηθ : η ≤ θ)
    (hρ₀ : ρ₀.IsCylindricRookStrip η) (T : CylindricSetValuedTableau ρ₀ θ (r + 1))
    (b : (onlyZeroLoop T).skewBoxes θ)
    (hb : b.1 ∈ ρ₀.skewBoxes θ) :
    (leftBranchFwdTableau hηθ hρ₀ T).entry b =
      Finset.univ.filter fun a : Fin r ↦ a.succ ∈ T.entry ⟨b.1, hb⟩ := rfl

private def leftBranchFwd {η θ : CylindricLoop k m} (hηθ : η ≤ θ) (r : ℕ)
    (z : Σ ρ₀ : η.rookStripsBelow, CylindricSetValuedTableau ρ₀.1 θ (r + 1)) :
    Σ μ : η.horizStripsBetween θ,
      {ρ₀' ∈ η.rookStripsBelow | ρ₀'.IsCylindricHorizStrip μ.1} ×
        Σ ρ₁ : μ.1.rookStripsBelow, CylindricSetValuedTableau ρ₁.1 θ r :=
  let hρ₀' := mem_rookStripsBelow_iff.mp z.1.2
  let σ := (CylindricSetValuedTableau.equivLoopChain z.2).tau 1
  let hp := leftBranch_props hηθ hρ₀' z.2
  ⟨⟨η ⊔ σ, mem_horizStripsBetween_iff.mpr ⟨hp.1, hp.2.1⟩⟩,
    ⟨rhoPrimeLoop hρ₀' σ,
      Finset.mem_filter.mpr ⟨mem_rookStripsBelow_iff.mpr hp.2.2.1, hp.2.2.2.1⟩⟩,
    ⟨onlyZeroLoop z.2, mem_rookStripsBelow_iff.mpr hp.2.2.2.2.1⟩,
    leftBranchFwdTableau hηθ hρ₀' z.2⟩

private def leftBranchInv {η θ : CylindricLoop k m} (r : ℕ)
    (w : Σ μ : η.horizStripsBetween θ,
      {ρ₀' ∈ η.rookStripsBelow | ρ₀'.IsCylindricHorizStrip μ.1} ×
        Σ ρ₁ : μ.1.rookStripsBelow, CylindricSetValuedTableau ρ₁.1 θ r) :
    Σ ρ₀ : η.rookStripsBelow, CylindricSetValuedTableau ρ₀.1 θ (r + 1) :=
  let hμ' := mem_horizStripsBetween_iff.mp w.1.2
  let hρ₀'' := Finset.mem_filter.mp w.2.1.2
  let hρ₀'_rook := mem_rookStripsBelow_iff.mp hρ₀''.1
  let hρ₁_rook := mem_rookStripsBelow_iff.mp w.2.2.1.2
  ⟨⟨w.2.1.1 ⊓ w.2.2.1.1, mem_rookStripsBelow_iff.mpr (leftBranchInv_rook hμ'.1 hρ₀'_rook hρ₁_rook)⟩,
    leftBranchInvTableau hμ'.2 hρ₀''.2 hρ₁_rook w.2.2.2⟩

private lemma leftBranch_left_inv {η θ : CylindricLoop k m} (hηθ : η ≤ θ) (r : ℕ) :
    Function.LeftInverse (leftBranchInv (η := η) (θ := θ) r) (leftBranchFwd hηθ r) := by
  rintro ⟨⟨ρ₀, hρ₀⟩, T⟩
  have hρ₀' := mem_rookStripsBelow_iff.mp hρ₀
  have hp := leftBranch_props hηθ hρ₀' T
  set σ := (CylindricSetValuedTableau.equivLoopChain T).tau 1
  have hinf : rhoPrimeLoop hρ₀' σ ⊓ onlyZeroLoop T = ρ₀ := hp.2.2.2.2.2.2.2
  have hheq : ∀ {a b : η.rookStripsBelow} (_ : a = b)
      (T₁ : CylindricSetValuedTableau a.1 θ (r + 1))
      (T₂ : CylindricSetValuedTableau b.1 θ (r + 1)),
      (∀ x (h1 : x ∈ a.1.skewBoxes θ) (h2 : x ∈ b.1.skewBoxes θ),
        T₁.entry ⟨x, h1⟩ = T₂.entry ⟨x, h2⟩) → HEq T₁ T₂ := by
    rintro a _ rfl T₁ T₂ h
    exact heq_of_eq (CylindricSetValuedTableau.ext (funext fun x ↦ h x.1 x.2 x.2))
  refine Sigma.ext (Subtype.ext hinf) (hheq (Subtype.ext hinf) _ _ fun x hx1 hx2 ↦ ?_)
  dsimp only [leftBranchFwd, leftBranchInv]
  rw [leftBranchInvTableau_entry]
  ext y
  rw [hp.2.2.2.2.2.2.1, Finset.mem_union]
  refine Fin.cases ?_ (fun a ↦ ?_) y
  · constructor
    · rintro (h | h) <;> split_ifs at h with hm
      · exact (mem_entry_zero_iff T ⟨x, hx2⟩).mpr hm
      · exact absurd h (Finset.notMem_empty _)
      · rw [Finset.mem_map] at h; obtain ⟨a, _, ha⟩ := h; exact absurd ha (Fin.succ_ne_zero a)
      · exact absurd h (Finset.notMem_empty _)
    · intro h0; left
      have hm : x ∈ ρ₀.skewBoxes σ := (mem_entry_zero_iff T ⟨x, hx2⟩).mp h0
      simp only [hm, ↓reduceIte, Finset.mem_singleton]
  · constructor
    · rintro (h | h) <;> split_ifs at h with hm
      · rw [Finset.mem_singleton] at h; exact absurd h (Fin.succ_ne_zero a)
      · exact absurd h (Finset.notMem_empty _)
      · rw [Finset.mem_map] at h; obtain ⟨a', ha', heq⟩ := h
        rw [leftBranchFwdTableau_entry hηθ hρ₀' T ⟨x, hm⟩ hx2] at ha'
        exact (Fin.succ_injective _ heq) ▸ (Finset.mem_filter.mp ha').2
      · exact absurd h (Finset.notMem_empty _)
    · intro ha; right
      have hb1 := mem_onlyZeroLoop_skewBoxes_of_ne_zero T ⟨x, hx2⟩ ha (Fin.succ_ne_zero a)
      simp only [hb1, ↓reduceDIte, Finset.mem_map]
      refine ⟨a, ?_, rfl⟩
      rw [leftBranchFwdTableau_entry hηθ hρ₀' T ⟨x, hb1⟩ hx2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩

private lemma leftBranchInv_tau_one {η θ μ ρ₀' ρ₁ : CylindricLoop k m}
    (hη_le_μ : η ≤ μ) (hμθ : μ ≤ θ) (hρ₀'_rook : ρ₀'.IsCylindricRookStrip η)
    (hρ₀'_horiz : ρ₀'.IsCylindricHorizStrip μ) (hρ₁_rook : ρ₁.IsCylindricRookStrip μ)
    (T' : CylindricSetValuedTableau ρ₁ θ r) (i : Fin k) :
    (CylindricSetValuedTableau.equivLoopChain
      (leftBranchInvTableau hμθ hρ₀'_horiz hρ₁_rook T')).tau 1 i =
      if ρ₀' i = μ i then (ρ₀' ⊓ ρ₁) i else μ i := by
  set ρ₀ : CylindricLoop k m := ρ₀' ⊓ ρ₁
  set T_inv := leftBranchInvTableau hμθ hρ₀'_horiz hρ₁_rook T'
  set σ := (CylindricSetValuedTableau.equivLoopChain T_inv).tau 1
  have hρ₀_le_σ : ρ₀ i ≤ σ i :=
    ((CylindricSetValuedTableau.equivLoopChain T_inv).eta_le_tau_le_theta 1).1 i
  have hσ_le_θ : σ i ≤ θ i :=
    ((CylindricSetValuedTableau.equivLoopChain T_inv).eta_le_tau_le_theta 1).2 i
  have h0_iff : ∀ j : ℤ, (hb : (i, j) ∈ ρ₀.skewBoxes θ) →
      (j < σ i ↔ ρ₀' i ≤ j ∧ j < μ i) := fun j hb ↦ by
    have hmem := mem_entry_zero_iff T_inv ⟨(i, j), hb⟩
    rw [mem_skewBoxes_iff] at hmem; dsimp only at hmem
    have hb0 := mem_skewBoxes_iff.mp hb; dsimp only at hb0
    have h0_in : (0 : Fin (r + 1)) ∈ T_inv.entry ⟨(i, j), hb⟩ ↔ ρ₀' i ≤ j ∧ j < μ i := by
      dsimp only [T_inv]; rw [leftBranchInvTableau_entry, Finset.mem_union]
      constructor
      · rintro (h | h) <;> split_ifs at h with hm
        · exact mem_skewBoxes_iff.mp hm
        · exact absurd h (Finset.notMem_empty _)
        · rw [Finset.mem_map] at h; obtain ⟨a, _, ha⟩ := h; exact absurd ha (Fin.succ_ne_zero a)
        · exact absurd h (Finset.notMem_empty _)
      · intro hm; left
        have hm' : (i, j) ∈ ρ₀'.skewBoxes μ := mem_skewBoxes_iff.mpr hm
        simp only [hm', ↓reduceIte, Finset.mem_singleton]
    rw [← h0_in, hmem]
    exact ⟨fun h ↦ ⟨hb0.1, h⟩, fun h ↦ h.2⟩
  split_ifs with heq
  · refine le_antisymm ?_ hρ₀_le_σ
    by_contra hlt; push Not at hlt
    have hb : (i, ρ₀ i) ∈ ρ₀.skewBoxes θ := mem_skewBoxes_iff.mpr (by
      change (ρ₀' ⊓ ρ₁) i ≤ ρ₀ i ∧ ρ₀ i < θ i
      have : (ρ₀' ⊓ ρ₁) i = ρ₀ i := rfl
      omega)
    have := (h0_iff (ρ₀ i) hb).mp hlt; omega
  · have hlt_μ : ρ₀' i < μ i := lt_of_le_of_ne (hρ₀'_rook.le.trans hη_le_μ i) heq
    have hρ₀'_le_ρ₁ : ρ₀' i ≤ ρ₁ i := by
      have hbd : μ i ≤ ρ₁ i + 1 := (isCylindricRookStrip_iff.mp hρ₁_rook).2 i; omega
    have hρ₀_eq : (ρ₀' ⊓ ρ₁) i = ρ₀' i := by rw [inf_apply]; omega
    have hρ₀_eq' : ρ₀ i = ρ₀' i := hρ₀_eq
    refine le_antisymm ?_ ?_
    · by_contra hgt; push Not at hgt
      have hb : (i, μ i) ∈ ρ₀.skewBoxes θ := mem_skewBoxes_iff.mpr (by
        change (ρ₀' ⊓ ρ₁) i ≤ μ i ∧ μ i < θ i; omega)
      have := (h0_iff (μ i) hb).mp hgt; omega
    · by_contra hlt; push Not at hlt
      have hμθ_i : μ i ≤ θ i := hμθ i
      have hb : (i, σ i) ∈ ρ₀.skewBoxes θ := mem_skewBoxes_iff.mpr (by
        change (ρ₀' ⊓ ρ₁) i ≤ σ i ∧ σ i < θ i
        have : (ρ₀' ⊓ ρ₁) i = ρ₀ i := rfl
        omega)
      exact lt_irrefl _ ((h0_iff (σ i) hb).mpr ⟨by omega, hlt⟩)

private lemma leftBranch_right_inv {η θ : CylindricLoop k m} (hηθ : η ≤ θ) (r : ℕ) :
    Function.RightInverse (leftBranchInv (η := η) (θ := θ) r) (leftBranchFwd hηθ r) := by
  rintro ⟨⟨μ, hμ⟩, ⟨ρ₀', hρ₀'⟩, ⟨ρ₁, hρ₁⟩, T'⟩
  have hμ' := mem_horizStripsBetween_iff.mp hμ
  have hη_le_μ : η ≤ μ := (isCylindricHorizStrip_iff.mp hμ'.1).1
  have hρ₀'' := Finset.mem_filter.mp hρ₀'
  have hρ₀'_rook : ρ₀'.IsCylindricRookStrip η := mem_rookStripsBelow_iff.mp hρ₀''.1
  have hρ₁_rook : ρ₁.IsCylindricRookStrip μ := mem_rookStripsBelow_iff.mp hρ₁
  set ρ₀ : CylindricLoop k m := ρ₀' ⊓ ρ₁
  have hρ₀_rook : ρ₀.IsCylindricRookStrip η := leftBranchInv_rook hμ'.1 hρ₀'_rook hρ₁_rook
  set T_inv := leftBranchInvTableau hμ'.2 hρ₀''.2 hρ₁_rook T'
  have hσ_eq : ∀ i : Fin k,
      (CylindricSetValuedTableau.equivLoopChain T_inv).tau 1 i =
        if ρ₀' i = μ i then ρ₀ i else μ i :=
    leftBranchInv_tau_one hη_le_μ hμ'.2 hρ₀'_rook hρ₀''.2 hρ₁_rook T'
  have hμ_eq : η ⊔ (CylindricSetValuedTableau.equivLoopChain T_inv).tau 1 = μ := by
    refine ext_fin fun i ↦ ?_
    rw [sup_apply, hσ_eq i]
    have h1 : ρ₀' i ≤ η i := hρ₀'_rook.le i
    have h2 : η i ≤ μ i := hη_le_μ i
    have h3 : ρ₀ i ≤ η i := hρ₀_rook.le i
    split_ifs with heq <;> omega
  have hρ₀'_eq : rhoPrimeLoop hρ₀_rook
      ((CylindricSetValuedTableau.equivLoopChain T_inv).tau 1) = ρ₀' := by
    refine ext_fin fun i ↦ ?_
    change (if (CylindricSetValuedTableau.equivLoopChain T_inv).tau 1 i = ρ₀ i
      then η i else ρ₀ i) = ρ₀' i
    rw [hσ_eq i]
    have h1 : ρ₀' i ≤ η i := hρ₀'_rook.le i
    have h2 : η i ≤ μ i := hη_le_μ i
    have h3 : μ i ≤ ρ₁ i + 1 := (isCylindricRookStrip_iff.mp hρ₁_rook).2 i
    have h4 : ρ₀ i = min (ρ₀' i) (ρ₁ i) := rfl
    split_ifs with heq1 heq2 <;> omega
  have hρ₁_eq : onlyZeroLoop T_inv = ρ₁ := by
    refine ext_fin fun i ↦ ?_
    rw [onlyZeroLoop_apply]
    have h1 : ρ₀ i ≤ ρ₁ i := (inf_le_right : ρ₀' ⊓ ρ₁ ≤ ρ₁) i
    have h2 : ρ₁ i ≤ θ i := T'.le i
    have hfilt : (Finset.Ico (ρ₀ i) (θ i)).filter (fun j ↦
        ∃ h : (i, j) ∈ ρ₀.skewBoxes θ, T_inv.entry ⟨(i, j), h⟩ = {0}) =
        Finset.Ico (ρ₀ i) (ρ₁ i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hj1, _⟩, hb, heq0⟩
        refine ⟨hj1, ?_⟩
        by_contra hge; push Not at hge
        have hb1 : (i, j) ∈ ρ₁.skewBoxes θ := mem_skewBoxes_iff.mpr (by dsimp only; omega)
        obtain ⟨a, ha⟩ := T'.nonempty ⟨(i, j), hb1⟩
        have hasucc : a.succ ∈ T_inv.entry ⟨(i, j), hb⟩ := by
          dsimp only [T_inv]; rw [leftBranchInvTableau_entry]
          exact Finset.mem_union_right _
            (by simp only [hb1, ↓reduceDIte, Finset.mem_map]; exact ⟨a, ha, rfl⟩)
        rw [heq0, Finset.mem_singleton] at hasucc
        exact Fin.succ_ne_zero a hasucc
      · rintro ⟨hj1, hj2⟩
        have hb : (i, j) ∈ ρ₀.skewBoxes θ := mem_skewBoxes_iff.mpr (by dsimp only; omega)
        have hnot1 : (i, j) ∉ ρ₁.skewBoxes θ := by rw [mem_skewBoxes_iff]; dsimp only; omega
        have hmem0 : (i, j) ∈ ρ₀'.skewBoxes μ := by
          rw [mem_skewBoxes_iff]; dsimp only
          have hle1 : ρ₁ i ≤ μ i := hρ₁_rook.le i
          have hmin : ρ₀ i = min (ρ₀' i) (ρ₁ i) := rfl; omega
        refine ⟨⟨hj1, hj2.trans_le h2⟩, hb, ?_⟩
        dsimp only [T_inv]; rw [leftBranchInvTableau_entry]
        simp only [hmem0, hnot1, ↓reduceIte, ↓reduceDIte, Finset.union_empty]
    unfold onlyZeroVal
    have hρ₀_eq : (ρ₀' ⊓ ρ₁) i = ρ₀ i := rfl
    rw [hρ₀_eq, hfilt, Int.card_Ico]; omega
  have hheq : ∀ {a b : η.horizStripsBetween θ} (_ : a = b)
      (p₁ : {ρ ∈ η.rookStripsBelow | ρ.IsCylindricHorizStrip a.1} ×
        Σ ρ₁ : a.1.rookStripsBelow, CylindricSetValuedTableau ρ₁.1 θ r)
      (p₂ : {ρ ∈ η.rookStripsBelow | ρ.IsCylindricHorizStrip b.1} ×
        Σ ρ₁ : b.1.rookStripsBelow, CylindricSetValuedTableau ρ₁.1 θ r),
      p₁.1.1 = p₂.1.1 → p₁.2.1.1 = p₂.2.1.1 →
      (∀ x (h1 : x ∈ p₁.2.1.1.skewBoxes θ) (h2 : x ∈ p₂.2.1.1.skewBoxes θ),
        p₁.2.2.entry ⟨x, h1⟩ = p₂.2.2.entry ⟨x, h2⟩) → HEq p₁ p₂ := by
    rintro a _ rfl ⟨⟨r1, _⟩, ⟨⟨s1, _⟩, T1⟩⟩ ⟨⟨r2, _⟩, ⟨⟨s2, _⟩, T2⟩⟩ hr hs hT
    dsimp only at hr hs hT; subst hr; subst hs
    exact heq_of_eq (Prod.ext rfl (Sigma.ext rfl
      (heq_of_eq (CylindricSetValuedTableau.ext (funext fun x ↦ hT x.1 x.2 x.2)))))
  refine Sigma.ext (Subtype.ext hμ_eq)
    (hheq (Subtype.ext hμ_eq) _ _ hρ₀'_eq hρ₁_eq fun x hx1 hx2 ↦ ?_)
  dsimp only [leftBranchFwd, leftBranchInv]
  rw [leftBranchFwdTableau_entry hηθ hρ₀_rook T_inv ⟨x, hx1⟩
    (skewBoxes_subset_skewBoxes (inf_le_right : ρ₀' ⊓ ρ₁ ≤ ρ₁) le_rfl hx2)]
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [T_inv]; rw [leftBranchInvTableau_entry, Finset.mem_union]
  simp only [hx2, ↓reduceDIte]
  constructor
  · rintro (h | h)
    · split_ifs at h with hm
      · rw [Finset.mem_singleton] at h; exact absurd h (Fin.succ_ne_zero a)
      · exact absurd h (Finset.notMem_empty _)
    · rw [Finset.mem_map] at h; obtain ⟨a', ha', heq⟩ := h
      exact (Fin.succ_injective _ heq) ▸ ha'
  · intro ha; right; rw [Finset.mem_map]; exact ⟨a, ha, rfl⟩

private def leftBranchEquiv {η θ : CylindricLoop k m} (hηθ : η ≤ θ) (r : ℕ) :
    (Σ ρ₀ : η.rookStripsBelow, CylindricSetValuedTableau ρ₀.1 θ (r + 1)) ≃
      Σ μ : η.horizStripsBetween θ,
        {ρ₀' ∈ η.rookStripsBelow | ρ₀'.IsCylindricHorizStrip μ.1} ×
          Σ ρ₁ : μ.1.rookStripsBelow, CylindricSetValuedTableau ρ₁.1 θ r where
  toFun := leftBranchFwd hηθ r
  invFun := leftBranchInv r
  left_inv := leftBranch_left_inv hηθ r
  right_inv := leftBranch_right_inv hηθ r

private lemma leftBranch_excess_eq {η θ ρ₀ : CylindricLoop k m} (hηθ : η ≤ θ)
    (hρ₀ : ρ₀.IsCylindricRookStrip η) (T : CylindricSetValuedTableau ρ₀ θ (r + 1)) :
    ρ₀.skewCard η + T.excess =
      (rhoPrimeLoop hρ₀ ((CylindricSetValuedTableau.equivLoopChain T).tau 1)).skewCard η +
        (onlyZeroLoop T).skewCard (η ⊔ (CylindricSetValuedTableau.equivLoopChain T).tau 1) +
        (leftBranchFwdTableau hηθ hρ₀ T).excess := by
  let σ := (CylindricSetValuedTableau.equivLoopChain T).tau 1
  let μ := η ⊔ σ
  let ρ₀' := rhoPrimeLoop hρ₀ σ
  let ρ₁ := onlyZeroLoop T
  have hp := leftBranch_props hηθ hρ₀ T
  have hρ₀_le_ρ₁ : ρ₀ ≤ ρ₁ := le_of_eq_of_le hp.2.2.2.2.2.2.2.symm inf_le_right
  have hsub : ρ₁.skewBoxes θ ⊆ ρ₀.skewBoxes θ := skewBoxes_subset_skewBoxes hρ₀_le_ρ₁ le_rfl
  let T' : CylindricSetValuedTableau ρ₁ θ r := leftBranchFwdTableau hηθ hρ₀ T
  have hcard_eq : ρ₀.skewCard σ = ρ₀'.skewCard μ := by
    rw [skewCard_def, skewCard_def, hp.2.2.2.2.2.2.1]
  have h0_split : ∀ b : ρ₀.skewBoxes θ,
      (T.entry b).card =
        (if b.1 ∈ ρ₀.skewBoxes σ then 1 else 0) +
        (if hb : b.1 ∈ ρ₁.skewBoxes θ then (T'.entry ⟨b.1, hb⟩).card else 0) := fun b ↦ by
    have h0in := mem_entry_zero_iff T b
    have hpos : ((T.entry b).filter (· ≠ 0)).card =
        if hb : b.1 ∈ ρ₁.skewBoxes θ then (T'.entry ⟨b.1, hb⟩).card else 0 := by
      split_ifs with hb
      · refine Finset.card_bij (fun x hx ↦ x.pred (Finset.mem_filter.mp hx).2)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [Fin.succ_pred] using (Finset.mem_filter.mp hx).1⟩)
          (fun _ _ _ _ h ↦ by have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this)
          (fun a ha ↦ ⟨a.succ, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp ha).2, Fin.succ_ne_zero a⟩, Fin.pred_succ a⟩)
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hne; exact hb (mem_onlyZeroLoop_skewBoxes_of_ne_zero T b hx hne)
    have hzero : ((T.entry b).filter (· = 0)).card = if b.1 ∈ ρ₀.skewBoxes σ then 1 else 0 := by
      split_ifs with hmem
      · have heq : (T.entry b).filter (· = 0) = {0} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h0in.mpr hmem, h⟩⟩
        rw [heq, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy heq; subst heq; exact hmem (h0in.mp hy)
    have hpart := Finset.card_filter_add_card_filter_not (s := T.entry b) (p := (· = 0))
    rw [← hpart, hzero]; exact congrArg (_ + ·) hpos
  have hentry_sum : T.entryCount = ρ₀.skewCard σ + T'.entryCount := by
    rw [CylindricSetValuedTableau.entryCount_def, CylindricSetValuedTableau.entryCount_def]
    simp_rw [h0_split]; rw [Finset.sum_add_distrib]
    congr 1
    · rw [skewCard_def, Finset.sum_boole, Nat.cast_id]
      have hsubσ : ρ₀.skewBoxes σ ⊆ ρ₀.skewBoxes θ :=
        skewBoxes_subset_skewBoxes le_rfl
          ((CylindricSetValuedTableau.equivLoopChain T).eta_le_tau_le_theta 1).2
      exact Finset.card_bij (fun b _ ↦ b.1) (fun b hb ↦ (Finset.mem_filter.mp hb).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, hsubσ hb⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun b : ρ₀.skewBoxes θ ↦ b.1 ∈ ρ₁.skewBoxes θ)]
      have hzero_rest :
          ∑ b ∈ Finset.univ.filter (fun b : ρ₀.skewBoxes θ ↦ ¬ b.1 ∈ ρ₁.skewBoxes θ),
          (if hb : b.1 ∈ ρ₁.skewBoxes θ then (T'.entry ⟨b.1, hb⟩).card else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by simp [(Finset.mem_filter.mp hb).2]
      rw [hzero_rest, add_zero]
      exact Finset.sum_bij (fun b hb ↦ ⟨b.1, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun b₁ _ b₂ _ h ↦ by cases b₁; cases b₂; cases h; rfl)
        (fun b _ ↦ ⟨⟨b.1, hsub b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        (fun b hb ↦ by simp [(Finset.mem_filter.mp hb).2])
  have h1 : ρ₀.skewCard θ + T.excess = T.entryCount := T.skewCard_add_excess
  have h2 : ρ₁.skewCard θ + T'.excess = T'.entryCount := T'.skewCard_add_excess
  have h3 : ρ₀'.skewCard η + η.skewCard μ = ρ₀'.skewCard μ :=
    skewCard_add hp.2.2.1.le (isCylindricHorizStrip_iff.mp hp.1).1
  have h4 : ρ₀.skewCard ρ₁ + ρ₁.skewCard θ = ρ₀.skewCard θ :=
    skewCard_add hρ₀_le_ρ₁ hp.2.2.2.2.2.1
  have h5 : ρ₀.skewCard ρ₁ + ρ₁.skewCard μ = ρ₀.skewCard μ :=
    skewCard_add hρ₀_le_ρ₁ hp.2.2.2.2.1.le
  have h6 : ρ₀.skewCard η + η.skewCard μ = ρ₀.skewCard μ :=
    skewCard_add hρ₀.le (isCylindricHorizStrip_iff.mp hp.1).1
  change ρ₀.skewCard η + T.excess = ρ₀'.skewCard η + ρ₁.skewCard μ + T'.excess
  omega

private lemma leftBranch_prod_eq {η θ ρ₀ : CylindricLoop k m} (hηθ : η ≤ θ)
    (hρ₀ : ρ₀.IsCylindricRookStrip η) (T : CylindricSetValuedTableau ρ₀ θ (r + 1))
    (β : R) (x : Fin (r + 1) → R) (t : ℤ → R) :
    ∏ b : ρ₀.skewBoxes θ, ∏ a ∈ T.entry b, fglAdd β (x a) (t ((a : ℤ) + boxContent b.1)) =
      (∏ b ∈ (rhoPrimeLoop hρ₀ ((CylindricSetValuedTableau.equivLoopChain T).tau 1)).skewBoxes
          (η ⊔ (CylindricSetValuedTableau.equivLoopChain T).tau 1),
        fglAdd β (x 0) (t (boxContent b))) *
        ∏ b : (onlyZeroLoop T).skewBoxes θ, ∏ a ∈ (leftBranchFwdTableau hηθ hρ₀ T).entry b,
          fglAdd β (x a.succ) (t ((a.succ : ℤ) + boxContent b.1)) := by
  let σ := (CylindricSetValuedTableau.equivLoopChain T).tau 1
  let μ := η ⊔ σ
  let ρ₀' := rhoPrimeLoop hρ₀ σ
  let ρ₁ := onlyZeroLoop T
  have hp := leftBranch_props hηθ hρ₀ T
  have hρ₀_le_ρ₁ : ρ₀ ≤ ρ₁ := le_of_eq_of_le hp.2.2.2.2.2.2.2.symm inf_le_right
  have hsub : ρ₁.skewBoxes θ ⊆ ρ₀.skewBoxes θ := skewBoxes_subset_skewBoxes hρ₀_le_ρ₁ le_rfl
  let T' : CylindricSetValuedTableau ρ₁ θ r := leftBranchFwdTableau hηθ hρ₀ T
  have hprod_split : ∀ b : ρ₀.skewBoxes θ,
      ∏ a ∈ T.entry b, fglAdd β (x a) (t ((a : ℤ) + boxContent b.1)) =
        (if b.1 ∈ ρ₀.skewBoxes σ then fglAdd β (x 0) (t (boxContent b.1)) else 1) *
        (if hb : b.1 ∈ ρ₁.skewBoxes θ then
          ∏ a ∈ T'.entry ⟨b.1, hb⟩, fglAdd β (x a.succ) (t ((a.succ : ℤ) + boxContent b.1))
        else 1) := fun b ↦ by
    have h0in := mem_entry_zero_iff T b
    rw [← Finset.prod_filter_mul_prod_filter_not (s := T.entry b) (p := (· = 0))]
    congr 1
    · split_ifs with hmem
      · have heq : (T.entry b).filter (· = 0) = {0} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h0in.mpr hmem, h⟩⟩
        rw [heq, Finset.prod_singleton]; simp
      · have heq : (T.entry b).filter (· = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro y hy he; subst he; exact hmem (h0in.mp hy)
        rw [heq, Finset.prod_empty]
    · split_ifs with hb
      · refine Finset.prod_bij (fun y hy ↦ y.pred (Finset.mem_filter.mp hy).2)
          (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [Fin.succ_pred] using (Finset.mem_filter.mp hy).1⟩)
          (fun _ _ _ _ h ↦ by have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this)
          (fun a ha ↦ ⟨a.succ, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp ha).2, Fin.succ_ne_zero a⟩, Fin.pred_succ a⟩)
          (fun _ _ ↦ by simp [Fin.succ_pred])
      · have heq : (T.entry b).filter (· ≠ 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro y hy hne; exact hb (mem_onlyZeroLoop_skewBoxes_of_ne_zero T b hy hne)
        rw [heq, Finset.prod_empty]
  simp_rw [hprod_split]; rw [Finset.prod_mul_distrib, hp.2.2.2.2.2.2.1]
  congr 1
  · rw [← Finset.prod_filter]
    have hsubσ : ρ₀.skewBoxes σ ⊆ ρ₀.skewBoxes θ :=
      skewBoxes_subset_skewBoxes le_rfl
        ((CylindricSetValuedTableau.equivLoopChain T).eta_le_tau_le_theta 1).2
    exact Finset.prod_bij (fun b _ ↦ b.1) (fun b hb ↦ (Finset.mem_filter.mp hb).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, hsubσ hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩) (fun _ _ ↦ rfl)
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun b : ρ₀.skewBoxes θ ↦ b.1 ∈ ρ₁.skewBoxes θ)]
    have hone_rest : ∏ b ∈ Finset.univ.filter (fun b : ρ₀.skewBoxes θ ↦ ¬ b.1 ∈ ρ₁.skewBoxes θ),
        (if hb : b.1 ∈ ρ₁.skewBoxes θ then
          ∏ a ∈ T'.entry ⟨b.1, hb⟩, fglAdd β (x a.succ) (t ((a.succ : ℤ) + boxContent b.1))
        else 1) = 1 :=
      Finset.prod_eq_one fun b hb ↦ by simp [(Finset.mem_filter.mp hb).2]
    rw [hone_rest, mul_one]
    exact Finset.prod_bij (fun b hb ↦ ⟨b.1, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun b₁ _ b₂ _ h ↦ by cases b₁; cases b₂; cases h; rfl)
      (fun b _ ↦ ⟨⟨b.1, hsub b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun b hb ↦ by simp [(Finset.mem_filter.mp hb).2, T'])

/-- Left branching recursion for `modCylindricGrothendieck`: splitting `Fin (r + 1)` into
`0` (`Fin 1`) and `Fin.succ` (`Fin r`) expresses `G_{θ // η}(x₀, …, x_r | t; β)` as a sum over
cylindric horizontal strips `μ / η` inside `θ / η`. -/
theorem modCylindricGrothendieck_succ (η θ : CylindricLoop k m) (β : R)
    (x : Fin (r + 1) → R) (t : ℤ → R) :
    modCylindricGrothendieck η θ β x t =
      ∑ μ ∈ η.horizStripsBetween θ,
        modCylindricGrothendieck η μ β (fun _ : Fin 1 ↦ x 0) t *
          modCylindricGrothendieck μ θ β (x ∘ Fin.succ) (fun c ↦ t (c + 1)) := by
  by_cases hηθ : η ≤ θ
  · rw [modCylindricGrothendieck_of_le hηθ]
    have hlhs : ∑ ρ ∈ η.rookStripsBelow, β ^ (ρ.skewCard η) * cylindricGrothendieck ρ θ β x t =
        ∑ z : (Σ ρ₀ : η.rookStripsBelow, CylindricSetValuedTableau ρ₀.1 θ (r + 1)),
          β ^ (z.1.1.skewCard η + z.2.excess) *
            ∏ b : z.1.1.skewBoxes θ, ∏ a ∈ z.2.entry b,
              fglAdd β (x a) (t ((a : ℤ) + boxContent b.1)) := by
      rw [Fintype.sum_sigma, Finset.univ_eq_attach]
      conv_lhs => rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun ρ₀ _ ↦ ?_
      rw [cylindricGrothendieck_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ by rw [← mul_assoc, ← pow_add]
    have hrhs : ∑ μ ∈ η.horizStripsBetween θ,
          modCylindricGrothendieck η μ β (fun _ : Fin 1 ↦ x 0) t *
            modCylindricGrothendieck μ θ β (x ∘ Fin.succ) (fun c ↦ t (c + 1)) =
        ∑ w : (Σ μ : η.horizStripsBetween θ,
          {ρ₀' ∈ η.rookStripsBelow | ρ₀'.IsCylindricHorizStrip μ.1} ×
            Σ ρ₁ : μ.1.rookStripsBelow, CylindricSetValuedTableau ρ₁.1 θ r),
          β ^ (w.2.1.1.skewCard η + w.2.2.1.1.skewCard w.1.1 + w.2.2.2.excess) *
            ((∏ b ∈ w.2.1.1.skewBoxes w.1.1, fglAdd β (x 0) (t (boxContent b))) *
              ∏ b : w.2.2.1.1.skewBoxes θ, ∏ a ∈ w.2.2.2.entry b,
                fglAdd β (x a.succ) (t ((a.succ : ℤ) + boxContent b.1))) := by
      rw [Fintype.sum_sigma, Finset.univ_eq_attach]
      conv_lhs => rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hμ' := mem_horizStripsBetween_iff.mp μ.2
      rw [modCylindricGrothendieck_one (isCylindricHorizStrip_iff.mp hμ'.1).1,
        modCylindricGrothendieck_of_le hμ'.2, Fintype.sum_prod_type, Finset.sum_mul,
        Finset.univ_eq_attach]
      conv_lhs => rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun ρ₀' _ ↦ ?_
      rw [Fintype.sum_sigma, Finset.mul_sum, Finset.univ_eq_attach]
      conv_lhs => rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
      rw [cylindricGrothendieck_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T' _ ↦ ?_
      have harg : ∀ (a : Fin r) (b : Fin k × ℤ),
          ((a : ℤ) + boxContent b) + 1 = (a.succ : ℤ) + boxContent b := fun a b ↦ by
        simp only [Fin.val_succ]; push_cast; ring
      simp only [Function.comp_apply, harg]; rw [pow_add, pow_add]; ring
    rw [hlhs, hrhs]
    refine Fintype.sum_equiv (leftBranchEquiv hηθ r) _ _ fun z ↦ ?_
    let hρ₀' := mem_rookStripsBelow_iff.mp z.1.2
    simp only [leftBranchEquiv, leftBranchFwd, Equiv.coe_fn_mk]
    rw [leftBranch_excess_eq hηθ hρ₀' z.2, leftBranch_prod_eq hηθ hρ₀' z.2 β x t]
    rfl
  · rw [modCylindricGrothendieck_eq_zero_of_not_le hηθ]
    have hemp : η.horizStripsBetween θ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro μ hμ; have h := mem_horizStripsBetween_iff.mp hμ
      exact hηθ ((isCylindricHorizStrip_iff.mp h.1).1.trans h.2)
    rw [hemp, Finset.sum_empty]

/-- Expanded form of `modCylindricGrothendieck_succ` showing the single-variable rook-strip sum
explicitly. -/
theorem modCylindricGrothendieck_succ_explicit (η θ : CylindricLoop k m) (β : R)
    (x : Fin (r + 1) → R) (t : ℤ → R) :
    modCylindricGrothendieck η θ β x t =
      ∑ μ ∈ η.horizStripsBetween θ,
        (∑ ρ ∈ η.rookStripsBelow.filter (fun ρ ↦ ρ.IsCylindricHorizStrip μ),
          β ^ (ρ.skewCard η) * ∏ b ∈ ρ.skewBoxes μ, fglAdd β (x 0) (t (boxContent b))) *
        modCylindricGrothendieck μ θ β (x ∘ Fin.succ) (fun c ↦ t (c + 1)) := by
  rw [modCylindricGrothendieck_succ]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [modCylindricGrothendieck_one
    (isCylindricHorizStrip_iff.mp (mem_horizStripsBetween_iff.mp hμ).1).1]

end Branching

/-! ### Concrete `(k, m) = (2, 2)` verification witness -/

section Witness22

variable {R : Type*} [CommSemiring R]

private def loop22' (a b : ℤ) (h1 : b ≤ a) (h2 : a - 2 ≤ b) : CylindricLoop 2 2 :=
  ofFin ![a, b] (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) (by simpa using h2)

private lemma loop22'_zero (a b : ℤ) (h1 : b ≤ a) (h2 : a - 2 ≤ b) :
    loop22' a b h1 h2 0 = a := ofFin_apply_fin _ _ _ (0 : Fin 2)

private lemma loop22'_one (a b : ℤ) (h1 : b ≤ a) (h2 : a - 2 ≤ b) :
    loop22' a b h1 h2 1 = b := ofFin_apply_fin _ _ _ (1 : Fin 2)

/-- Existence of the `(2, 2)` cylindric loop `(3, 2)` (corresponding to `λ̂[0] = ν[1]` for
`λ = ν = (1, 0)` on `Gr(2, 4)`). -/
theorem exists_cylindricLoop_two_two_three_two :
    ∃ θ : CylindricLoop 2 2, θ 0 = 3 ∧ θ 1 = 2 :=
  ⟨loop22' 3 2 (by omega) (by omega), loop22'_zero _ _ _ _, loop22'_one _ _ _ _⟩

/-- Concrete `(k, m) = (2, 2)` witness matching `Gr(2, 4)` with `λ = ν = (1, 0)` and
`θ = λ̂[0] = ν[1] = (3, 2)`: for any `4`-periodic equivariant parameters `t`,
`G_{(3, 2) // (3, 2)}(x₀, x₁ | τ² t; β)` equals
`(1 + β(x₀ ⊕ t₀))(1 + β(x₁ ⊕ t₁))(1 + β(x₀ ⊕ t₂))(1 + β(x₁ ⊕ t₃))`. -/
theorem modCylindricGrothendieck_two_two_self (θ : CylindricLoop 2 2) (hθ0 : θ 0 = 3)
    (hθ1 : θ 1 = 2) (β : R) (x : Fin 2 → R) {t : ℤ → R} (ht : ∀ c : ℤ, t (c + 4) = t c) :
    modCylindricGrothendieck θ θ β x (fun c ↦ t (c + 2)) =
      (1 + β * fglAdd β (x 0) (t 0)) * (1 + β * fglAdd β (x 1) (t 1)) *
      (1 + β * fglAdd β (x 0) (t 2)) * (1 + β * fglAdd β (x 1) (t 3)) := by
  have hθ2 : θ 2 = 1 := by have h := θ.periodic 0; norm_num at h; rw [hθ0] at h; omega
  have hself_horiz : θ.horizStripsBetween θ = {θ} := by
    ext μ; rw [mem_horizStripsBetween_iff, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 (isCylindricHorizStrip_iff.mp h1).1,
      fun h ↦ by rw [h]; exact ⟨isCylindricHorizStrip_refl θ, le_rfl⟩⟩
  have h1var : ∀ (y : Fin 1 → R) (s : ℤ → R),
      modCylindricGrothendieck θ θ β y s =
        (1 + β * fglAdd β (y 0) (s 2)) * (1 + β * fglAdd β (y 0) (s 0)) := by
    intro y s
    let ρ₁₀ := loop22' 2 2 (by omega) (by omega); let ρ₀₁ := loop22' 3 1 (by omega) (by omega)
    let ρ₁₁ := loop22' 2 1 (by omega) (by omega)
    have hmk : ∀ ρ : CylindricLoop 2 2, ∀ a b h1 h2, ρ 0 = a → ρ 1 = b →
        ρ = loop22' a b h1 h2 := fun ρ a b h1 h2 ha hb ↦ ext_fin fun i ↦ by
      fin_cases i
      · exact ha.trans (loop22'_zero a b h1 h2).symm
      · exact hb.trans (loop22'_one a b h1 h2).symm
    have hrook_set : θ.rookStripsBelow = {θ, ρ₁₀, ρ₀₁, ρ₁₁} := by
      ext ρ; simp only [mem_rookStripsBelow_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        have hfin := isCylindricRookStrip_iff_fin.mp h
        have h0 : ρ 0 ≤ θ 0 ∧ θ 1 ≤ ρ 0 ∧ θ 0 ≤ ρ 0 + 1 := hfin 0
        have h1 : ρ 1 ≤ θ 1 ∧ θ 2 ≤ ρ 1 ∧ θ 1 ≤ ρ 1 + 1 := hfin 1
        rw [hθ0, hθ1] at h0; rw [hθ1, hθ2] at h1
        rcases (show ρ 0 = 3 ∨ ρ 0 = 2 by omega) with hr0 | hr0 <;>
          rcases (show ρ 1 = 2 ∨ ρ 1 = 1 by omega) with hr1 | hr1
        · left; refine ext_fin fun i ↦ ?_
          fin_cases i
          · exact hr0.trans hθ0.symm
          · exact hr1.trans hθ1.symm
        · right; right; left; exact hmk ρ 3 1 _ _ hr0 hr1
        · right; left; exact hmk ρ 2 2 _ _ hr0 hr1
        · right; right; right; exact hmk ρ 2 1 _ _ hr0 hr1
      · rintro (h | h | h | h)
        · rw [h]; exact isCylindricRookStrip_refl θ
        all_goals
          rw [h]; refine isCylindricRookStrip_iff_fin.mpr fun i ↦ ?_
          fin_cases i <;>
            simp only [Nat.cast_zero, Nat.cast_one, zero_add, show (1 : ℤ) + 1 = 2 from rfl,
              ρ₁₀, ρ₀₁, ρ₁₁, hθ0, hθ1, hθ2, loop22'_zero, loop22'_one] <;> omega
    have hfilt_eq : θ.rookStripsBelow.filter (fun ρ ↦ ρ.IsCylindricHorizStrip θ) =
        θ.rookStripsBelow := Finset.filter_true_of_mem fun _ hρ ↦
      (mem_rookStripsBelow_iff.mp hρ).isCylindricHorizStrip
    have hne : θ ≠ ρ₁₀ ∧ θ ≠ ρ₀₁ ∧ θ ≠ ρ₁₁ ∧ ρ₁₀ ≠ ρ₀₁ ∧ ρ₁₀ ≠ ρ₁₁ ∧ ρ₀₁ ≠ ρ₁₁ := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        first
        | (have := congrArg (fun f : CylindricLoop 2 2 ↦ f 0) h
           simp only [hθ0, ρ₁₀, ρ₀₁, ρ₁₁, loop22'_zero] at this; omega)
        | (have := congrArg (fun f : CylindricLoop 2 2 ↦ f 1) h
           simp only [hθ1, ρ₁₀, ρ₀₁, ρ₁₁, loop22'_one] at this; omega)
    have hb10 : ρ₁₀.skewBoxes θ = {((0 : Fin 2), (2 : ℤ))} := by
      ext ⟨i, j⟩; rw [mem_skewBoxes_iff, Finset.mem_singleton]; fin_cases i <;>
        simp [ρ₁₀, loop22'_zero, loop22'_one, hθ0, hθ1]; omega
    have hb01 : ρ₀₁.skewBoxes θ = {((1 : Fin 2), (1 : ℤ))} := by
      ext ⟨i, j⟩; rw [mem_skewBoxes_iff, Finset.mem_singleton]; fin_cases i <;>
        simp [ρ₀₁, loop22'_zero, loop22'_one, hθ0, hθ1]; omega
    have hb11 : ρ₁₁.skewBoxes θ = {((0 : Fin 2), (2 : ℤ)), ((1 : Fin 2), (1 : ℤ))} := by
      ext ⟨i, j⟩; rw [mem_skewBoxes_iff, Finset.mem_insert, Finset.mem_singleton]; fin_cases i <;>
        simp [ρ₁₁, loop22'_zero, loop22'_one, hθ0, hθ1] <;> omega
    rw [modCylindricGrothendieck_one le_rfl, hfilt_eq, hrook_set,
      Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.2.2]), Finset.sum_singleton]
    have hnot : ((0 : Fin 2), (2 : ℤ)) ∉ ({((1 : Fin 2), (1 : ℤ))} : Finset (Fin 2 × ℤ)) := by
      decide
    rw [skewCard_self, skewBoxes_self, skewCard_def, skewCard_def, skewCard_def, hb10, hb01, hb11,
      Finset.card_singleton, Finset.card_singleton, Finset.card_insert_of_notMem hnot,
      Finset.card_singleton, Finset.prod_empty, Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_insert hnot, Finset.prod_singleton]
    simp only [boxContent_apply]; norm_num; ring
  rw [modCylindricGrothendieck_succ, hself_horiz, Finset.sum_singleton, h1var, h1var]
  have ht4 : t (2 + 2) = t 0 := by simpa using ht 0
  have ht5 : t (2 + 1 + 2) = t 1 := by simpa using ht 1
  rw [show (x ∘ Fin.succ) 0 = x 1 from rfl, ht4, show (0 : ℤ) + 2 = 2 by norm_num, ht5,
    show (0 : ℤ) + 1 + 2 = 3 by norm_num]; ring

end Witness22

end CylindricLoop

end PaperLib
