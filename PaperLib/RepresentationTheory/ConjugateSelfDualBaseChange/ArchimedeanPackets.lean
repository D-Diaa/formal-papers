module

public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant
public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.UnramifiedBaseChange
public import TauCeti.GroupTheory.Perm.SumCongr

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Archimedean Discrete-Series $L$-Packet Base Change

This module builds on `UnramifiedBaseChange` to establish the archimedean discrete-series
$L$-packet theory and twisted character matching for $U(p, q)$ and $\mathrm{GL}_{p+q}(\mathbb{C})$:

* Regular half-integral Harish-Chandra parameters `ArchimedeanHCParam n` and their canonical
  bijection with `TauCeti.DominantWeight n`.
* Harish-Chandra discrete-series chambers `DiscreteSeriesChamber p q` of cardinality
  $\binom{p+q}{p}$, Kostant coset representatives `kostantPerm`, and the exact Weyl-group
  coset decomposition `weylGroupEquivChamberProd`.
* Harish-Chandra discrete-series characters `discreteSeriesCharacter`, stability of the packet
  sum `sum_discreteSeriesCharacter_eq_weylChar` and `stableDiscreteSeriesChar_perm`, and the
  Euler-Poincar\'e trace identity `sum_eulerPoincareTrace_packet` /
  `clozelLabesse_normalized_eulerPoincareTrace`.
* Archimedean Weil group characters `archimedeanWeilChar` of parity sign $(-1)^{n-1}$ and
  exact twisted character matching `archimedeanBaseChangeTwistedChar_eq_stableSum`.
-/

public section

open scoped BigOperators

namespace ConjugateSelfDualBaseChange

section ArchimedeanLPacket

/-- A **regular half-integral Harish-Chandra parameter** for $U(p, q)$ ($p + q = n$): a strictly
decreasing tuple $a_0 > a_1 > \dots > a_{n-1}$ in $\mathbb{Z} + (n - 1)/2$. -/
@[ext]
structure ArchimedeanHCParam (n : ℕ) where
  /-- The Harish-Chandra coordinates $a_i \in \mathbb{Z} + (n - 1)/2 \subset \mathbb{Q}$. -/
  toRat : Fin n → ℚ
  /-- Regularity (strict dominance): $a_0 > a_1 > \dots > a_{n-1}$. -/
  strictAnti : StrictAnti toRat
  /-- Half-integrality with parity $(n - 1)/2$: each $a_i - (n - 1)/2$ is an integer. -/
  halfIntParity : ∀ i : Fin n, ∃ k : ℤ, toRat i = (k : ℚ) + ((n : ℚ) - 1) / 2

namespace ArchimedeanHCParam

variable {n : ℕ}

/-- The shifted integer coordinates $\mu_i = a_i + (n - 1)/2 \in \mathbb{Z}$. -/
noncomputable def shiftedInt (a : ArchimedeanHCParam n) (i : Fin n) : ℤ :=
  (a.halfIntParity i).choose + ((n : ℤ) - 1)

theorem shiftedInt_cast (a : ArchimedeanHCParam n) (i : Fin n) :
    (a.shiftedInt i : ℚ) = a.toRat i + ((n : ℚ) - 1) / 2 := by
  have h := (a.halfIntParity i).choose_spec
  rw [shiftedInt, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  linarith

theorem strictAnti_shiftedInt (a : ArchimedeanHCParam n) : StrictAnti a.shiftedInt := by
  intro i j hij
  have hrat : (a.shiftedInt j : ℚ) < (a.shiftedInt i : ℚ) := by
    rw [shiftedInt_cast, shiftedInt_cast]
    linarith [a.strictAnti hij]
  exact_mod_cast hrat

/-- The integer twice-parameter $2 a_i \in \mathbb{Z}$, satisfying $2 a_i \equiv n - 1 \pmod 2$. -/
noncomputable def twiceInt (a : ArchimedeanHCParam n) (i : Fin n) : ℤ :=
  2 * (a.halfIntParity i).choose + ((n : ℤ) - 1)

theorem twiceInt_cast (a : ArchimedeanHCParam n) (i : Fin n) :
    (a.twiceInt i : ℚ) = 2 * a.toRat i := by
  have h := (a.halfIntParity i).choose_spec
  rw [twiceInt, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast,
    Int.cast_one]
  linarith

theorem neg_one_zpow_twiceInt (a : ArchimedeanHCParam n) (i : Fin n) (hn : 1 ≤ n) :
    (-1 : ℂ) ^ (a.twiceInt i) = (conjugateSelfDualSign n : ℂ) := by
  rw [twiceInt, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
    show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, conjugateSelfDualSign_def]
  have hsub : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hsub, zpow_natCast]
  norm_cast

/-- The dominant weight $\lambda \in \mathrm{DominantWeight}\,n$ with
$\lambda_i = a_i - \rho_i = \mu_i - (n - 1 - i)$ indexing the finite-dimensional coefficient
system $F_\lambda$ of the same infinitesimal character as $a$. -/
noncomputable def toDominantWeight (a : ArchimedeanHCParam n) : TauCeti.DominantWeight n :=
  ⟨fun i ↦ a.shiftedInt i - TauCeti.glRho n i, by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h1 : a.shiftedInt j + ((j : ℕ) - (i : ℕ) : ℤ) ≤ a.shiftedInt i := by
        have hstep : ∀ d : ℕ, ∀ (u v : Fin n), (v : ℕ) = (u : ℕ) + d →
            a.shiftedInt v + (d : ℤ) ≤ a.shiftedInt u := by
          intro d
          induction d with
          | zero =>
            intro u v huv
            have : u = v := Fin.ext (by omega)
            subst this; simp
          | succ d ih =>
            intro u v huv
            let w : Fin n := ⟨(u : ℕ) + d, by omega⟩
            have hlt' : w < v := by change (u : ℕ) + d < (v : ℕ); omega
            have hstrict : a.shiftedInt v < a.shiftedInt w := a.strictAnti_shiftedInt hlt'
            have hrec := ih u w rfl
            omega
        have := hstep ((j : ℕ) - (i : ℕ)) i j (by omega)
        have hcast : (((j : ℕ) - (i : ℕ) : ℕ) : ℤ) = ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) :=
          Nat.cast_sub (le_of_lt hlt)
        omega
      simp only [TauCeti.glRho_apply]
      omega⟩

@[grind =]
theorem toDominantWeight_add_glRho (a : ArchimedeanHCParam n) (i : Fin n) :
    a.toDominantWeight.1 i + TauCeti.glRho n i = a.shiftedInt i := by
  simp [toDominantWeight]

/-- Construct an `ArchimedeanHCParam n` from a `TauCeti.DominantWeight n` via $a = \lambda + \rho$.
-/
def ofDominantWeight (lam : TauCeti.DominantWeight n) : ArchimedeanHCParam n where
  toRat i := (lam.1 i : ℚ) + ((n : ℚ) - 1) / 2 - (i : ℚ)
  strictAnti := by
    intro i j hij
    have hlam : (lam.1 j : ℚ) ≤ (lam.1 i : ℚ) := by exact_mod_cast lam.2 (le_of_lt hij)
    have hij' : ((i : ℕ) : ℚ) < ((j : ℕ) : ℚ) := by exact_mod_cast hij
    linarith
  halfIntParity i := ⟨lam.1 i - (i : ℤ), by push_cast; ring⟩

/-- Canonical bijection between regular half-integral Harish-Chandra parameters and dominant
weights of $\mathrm{GL}_n$. -/
noncomputable def equivDominantWeight (n : ℕ) :
    ArchimedeanHCParam n ≃ TauCeti.DominantWeight n where
  toFun := toDominantWeight
  invFun := ofDominantWeight
  left_inv a := by
    ext i
    simp only [ofDominantWeight, toDominantWeight, TauCeti.glRho_apply, Int.cast_sub,
      Int.cast_natCast, Int.cast_one]
    have hs := a.shiftedInt_cast i
    linarith
  right_inv lam := by
    ext i
    have hs : ((ofDominantWeight lam).shiftedInt i : ℚ) =
        ((lam.1 i : ℚ) + ((n : ℚ) - 1) / 2 - (i : ℚ)) + ((n : ℚ) - 1) / 2 :=
      (ofDominantWeight lam).shiftedInt_cast i
    have hrat : ((ofDominantWeight lam).shiftedInt i : ℚ) =
        ((lam.1 i + TauCeti.glRho n i : ℤ) : ℚ) := by
      simp only [TauCeti.glRho_apply, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      linarith
    have hint : (ofDominantWeight lam).shiftedInt i = lam.1 i + TauCeti.glRho n i := by
      exact_mod_cast hrat
    simp [toDominantWeight, hint]

end ArchimedeanHCParam

/-- The **Harish-Chandra discrete-series chambers** for $U(p, q)$: the $p$-element subsets
$S \subseteq \mathrm{Fin}(p + q)$ parameterizing the discrete-series $L$-packet
$\Pi_\varphi(U(p, q))$ of size $\binom{p+q}{p}$. -/
abbrev DiscreteSeriesChamber (p q : ℕ) : Type :=
  { S : Finset (Fin (p + q)) // S.card = p }

/-- The cardinality of the discrete-series $L$-packet $\Pi_\varphi(U(p, q))$ is $\binom{p+q}{p}$. -/
theorem card_discreteSeriesChamber (p q : ℕ) :
    Fintype.card (DiscreteSeriesChamber p q) = Nat.choose (p + q) p := by
  have heq : DiscreteSeriesChamber p q ≃
      (Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))) :=
    { toFun S := ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun S := ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The minimal-length **Kostant coset representative** $w_S \in S_{p+q}$ attached to a chamber
$S \in \mathrm{DiscreteSeriesChamber}\,p\,q$: it sends `Fin p` order-preservingly onto $S$ and
`Fin q` order-preservingly onto $S^c$. -/
noncomputable def kostantPerm {p q : ℕ} (S : DiscreteSeriesChamber p q) :
    Equiv.Perm (Fin (p + q)) :=
  let eS := S.1.orderIsoOfFin S.2
  let hSc : S.1ᶜ.card = q := by
    rw [Finset.card_compl, Fintype.card_fin, S.2]; omega
  let eSc := S.1ᶜ.orderIsoOfFin hSc
  let eTot : Fin p ⊕ Fin q ≃ Fin (p + q) :=
    { toFun
        | Sum.inl i => (eS i).1
        | Sum.inr j => (eSc j).1
      invFun x :=
        if hx : x ∈ S.1 then Sum.inl (eS.symm ⟨x, hx⟩)
        else Sum.inr (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)
      left_inv
        | Sum.inl i => by simp
        | Sum.inr j => by
          have hnot : (eSc j).1 ∉ S.1 := Finset.mem_compl.mp (eSc j).2
          simp [hnot]
      right_inv x := by
        by_cases hx : x ∈ S.1
        · simp [hx]
        · simp [hx] }
  finSumFinEquiv.symm.trans eTot

theorem kostantPerm_castAdd {p q : ℕ} (S : DiscreteSeriesChamber p q) (i : Fin p) :
    kostantPerm S (Fin.castAdd q i) = (S.1.orderIsoOfFin S.2 i).1 := by
  simp [kostantPerm]

theorem kostantPerm_natAdd {p q : ℕ} (S : DiscreteSeriesChamber p q) (j : Fin q) :
    kostantPerm S (Fin.natAdd p j) =
      (S.1ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega) j).1 := by
  simp [kostantPerm]

theorem kostantPerm_mem_iff {p q : ℕ} (S : DiscreteSeriesChamber p q) (x : Fin (p + q)) :
    kostantPerm S x ∈ S.1 ↔ (x : ℕ) < p := by
  cases hx : finSumFinEquiv.symm x with
  | inl i =>
    have hxEq : x = Fin.castAdd q i := by
      simpa using congrArg finSumFinEquiv hx
    subst hxEq
    rw [kostantPerm_castAdd, Fin.val_castAdd]
    exact iff_of_true (S.1.orderIsoOfFin S.2 i).2 i.2
  | inr j =>
    have hxEq : x = Fin.natAdd p j := by
      simpa using congrArg finSumFinEquiv hx
    subst hxEq
    have hSc : S.1ᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega
    rw [kostantPerm_natAdd, Fin.val_natAdd]
    have hnot : (S.1ᶜ.orderIsoOfFin hSc j).1 ∉ S.1 :=
      Finset.mem_compl.mp (S.1ᶜ.orderIsoOfFin hSc j).2
    have hge : ¬ (p + j.1 < p) := by omega
    exact iff_of_false hnot hge

theorem kostantPerm_strictMono_left {p q : ℕ} (S : DiscreteSeriesChamber p q) :
    StrictMono (fun i : Fin p ↦ kostantPerm S (Fin.castAdd q i)) := by
  intro i₁ i₂ h
  dsimp only
  rw [kostantPerm_castAdd, kostantPerm_castAdd]
  exact (S.1.orderIsoOfFin S.2).strictMono h

theorem kostantPerm_strictMono_right {p q : ℕ} (S : DiscreteSeriesChamber p q) :
    StrictMono (fun j : Fin q ↦ kostantPerm S (Fin.natAdd p j)) := by
  intro j₁ j₂ h
  dsimp only
  have hSc : S.1ᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega
  rw [kostantPerm_natAdd, kostantPerm_natAdd]
  exact (S.1ᶜ.orderIsoOfFin hSc).strictMono h

/-- **Exact Weyl-group coset decomposition** $S_{p+q} \simeq \mathrm{DiscreteSeriesChamber}\,p\,q
\times (S_p \times S_q)$ sending $(S, w_p, w_q) \mapsto w_S \cdot (w_p \oplus w_q)$. -/
noncomputable def weylGroupEquivChamberProd (p q : ℕ) :
    Equiv.Perm (Fin (p + q)) ≃
      DiscreteSeriesChamber p q × (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :=
  Equiv.symm
    (Equiv.ofBijective
      (fun x : DiscreteSeriesChamber p q × (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) ↦
        kostantPerm x.1 * Equiv.Perm.finSumPerm x.2.1 x.2.2)
      (by
        constructor
        · intro ⟨S₁, wp₁, wq₁⟩ ⟨S₂, wp₂, wq₂⟩ hEq
          have hS : S₁ = S₂ := by
            apply Subtype.ext
            ext y
            constructor
            · intro hy
              let i : Fin p := (S₁.1.orderIsoOfFin S₁.2).symm ⟨y, hy⟩
              have hy1 : kostantPerm S₁ (Fin.castAdd q i) = y := by
                rw [kostantPerm_castAdd]
                exact congrArg Subtype.val ((S₁.1.orderIsoOfFin S₁.2).apply_symm_apply ⟨y, hy⟩)
              have hval := Equiv.Perm.congr_fun hEq (Fin.castAdd q (wp₁⁻¹ i))
              simp only [Equiv.Perm.mul_apply, Equiv.Perm.finSumPerm_apply_castAdd] at hval
              have hwp1 : wp₁ (wp₁⁻¹ i) = i := by simp
              rw [hwp1, hy1] at hval
              rw [hval]
              exact (kostantPerm_mem_iff S₂ _).mpr
                (by rw [Fin.val_castAdd]; exact (wp₂ (wp₁⁻¹ i)).2)
            · intro hy
              let i : Fin p := (S₂.1.orderIsoOfFin S₂.2).symm ⟨y, hy⟩
              have hy2 : kostantPerm S₂ (Fin.castAdd q i) = y := by
                rw [kostantPerm_castAdd]
                exact congrArg Subtype.val ((S₂.1.orderIsoOfFin S₂.2).apply_symm_apply ⟨y, hy⟩)
              have hval := Equiv.Perm.congr_fun hEq (Fin.castAdd q (wp₂⁻¹ i))
              simp only [Equiv.Perm.mul_apply, Equiv.Perm.finSumPerm_apply_castAdd] at hval
              have hwp2 : wp₂ (wp₂⁻¹ i) = i := by simp
              rw [hwp2, hy2] at hval
              rw [← hval]
              exact (kostantPerm_mem_iff S₁ _).mpr
                (by rw [Fin.val_castAdd]; exact (wp₁ (wp₂⁻¹ i)).2)
          subst hS
          have hblk : Equiv.Perm.finSumPerm wp₁ wq₁ = Equiv.Perm.finSumPerm wp₂ wq₂ :=
            mul_left_cancel hEq
          have hwp : wp₁ = wp₂ := by
            apply Equiv.ext; intro i
            have := Equiv.Perm.congr_fun hblk (Fin.castAdd q i)
            rw [Equiv.Perm.finSumPerm_apply_castAdd, Equiv.Perm.finSumPerm_apply_castAdd] at this
            exact Fin.castAdd_injective p q this
          have hwq : wq₁ = wq₂ := by
            apply Equiv.ext; intro j
            have := Equiv.Perm.congr_fun hblk (Fin.natAdd p j)
            rw [Equiv.Perm.finSumPerm_apply_natAdd, Equiv.Perm.finSumPerm_apply_natAdd] at this
            exact Fin.natAdd_injective q p this
          simp [hwp, hwq]
        · intro w
          let S_set : Finset (Fin (p + q)) :=
            Finset.univ.image fun i : Fin p ↦ w (Fin.castAdd q i)
          have hScard : S_set.card = p := by
            have hinj : Function.Injective (fun i : Fin p ↦ w (Fin.castAdd q i)) :=
              w.injective.comp (Fin.castAdd_injective p q)
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          let S : DiscreteSeriesChamber p q := ⟨S_set, hScard⟩
          let u : Equiv.Perm (Fin (p + q)) := (kostantPerm S)⁻¹ * w
          have hu_lt : ∀ i : Fin p, (u (Fin.castAdd q i) : ℕ) < p := by
            intro i
            rw [← kostantPerm_mem_iff S]
            have hku : kostantPerm S (u (Fin.castAdd q i)) = w (Fin.castAdd q i) := by
              simp [u]
            rw [hku]
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have hu_ge : ∀ j : Fin q, p ≤ (u (Fin.natAdd p j) : ℕ) := by
            intro j
            by_contra hlt
            push Not at hlt
            have hmem : w (Fin.natAdd p j) ∈ S.1 := by
              have h1 := (kostantPerm_mem_iff S (u (Fin.natAdd p j))).mpr hlt
              have hku : kostantPerm S (u (Fin.natAdd p j)) = w (Fin.natAdd p j) := by
                simp [u]
              rwa [hku] at h1
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
            have := congrArg Fin.val (w.injective hi)
            simp only [Fin.val_castAdd, Fin.val_natAdd] at this
            omega
          let wp : Equiv.Perm (Fin p) :=
            Equiv.ofBijective (fun i : Fin p ↦ ⟨(u (Fin.castAdd q i) : ℕ), hu_lt i⟩)
              (Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦ by
                have hv : u (Fin.castAdd q i₁) = u (Fin.castAdd q i₂) :=
                  Fin.ext (congrArg (Fin.val (n := p)) h)
                exact Fin.castAdd_injective p q (u.injective hv))
          let wq : Equiv.Perm (Fin q) :=
            Equiv.ofBijective (fun j : Fin q ↦ ⟨(u (Fin.natAdd p j) : ℕ) - p, by
                have hlt := (u (Fin.natAdd p j)).2
                have hge := hu_ge j
                omega⟩)
              (Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ by
                have hv := congrArg (Fin.val (n := q)) h
                dsimp only at hv
                have h1 := hu_ge j₁
                have h2 := hu_ge j₂
                have huEq : u (Fin.natAdd p j₁) = u (Fin.natAdd p j₂) := Fin.ext (by omega)
                exact Fin.natAdd_injective q p (u.injective huEq))
          refine ⟨(S, wp, wq), ?_⟩
          have huEq : u = Equiv.Perm.finSumPerm wp wq := by
            apply Equiv.ext; intro x
            cases hx : finSumFinEquiv.symm x with
            | inl i =>
              have hxe : x = Fin.castAdd q i := by
                simpa using congrArg finSumFinEquiv hx
              subst hxe
              rw [Equiv.Perm.finSumPerm_apply_castAdd]
              apply Fin.ext
              rfl
            | inr j =>
              have hxe : x = Fin.natAdd p j := by
                simpa using congrArg finSumFinEquiv hx
              subst hxe
              rw [Equiv.Perm.finSumPerm_apply_natAdd]
              apply Fin.ext
              have hwq_val : (wq j : ℕ) = (u (Fin.natAdd p j) : ℕ) - p := rfl
              rw [Fin.val_natAdd, hwq_val]
              have := hu_ge j
              omega
          calc
            kostantPerm S * Equiv.Perm.finSumPerm wp wq = kostantPerm S * u := by rw [huEq]
            _ = w := by simp [u]))

theorem weylGroupEquivChamberProd_symm_apply (p q : ℕ)
    (x : DiscreteSeriesChamber p q × (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))) :
    (weylGroupEquivChamberProd p q).symm x =
      kostantPerm x.1 * Equiv.Perm.finSumPerm x.2.1 x.2.2 := (rfl)

/-- The **Harish-Chandra discrete-series character** $\Theta_{\pi_S}(t)$ on the compact Cartan
torus $T_c \cong U(1)^{p+q}$ for the member $\pi_S \in \Pi_\varphi(U(p, q))$ indexed by chamber
$S \in \mathrm{DiscreteSeriesChamber}\,p\,q$. -/
noncomputable def discreteSeriesCharacter (p q : ℕ) (a : ArchimedeanHCParam (p + q))
    (S : DiscreteSeriesChamber p q) (t : Fin (p + q) → ℂˣ) : ℂ :=
  ((-1 : ℂ) ^ (p * q)) * ((Equiv.Perm.sign (kostantPerm S) : ℤ) : ℂ) *
    (∑ wK : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
      ((Equiv.Perm.sign wK.1 : ℤ) : ℂ) * ((Equiv.Perm.sign wK.2 : ℤ) : ℂ) *
        ∏ j : Fin (p + q),
          ((t j ^ a.shiftedInt ((kostantPerm S * Equiv.Perm.finSumPerm wK.1 wK.2) j) : ℂˣ) : ℂ)) /
    TauCeti.glWeylDenom (p + q) t

/-- **Stability of the discrete-series $L$-packet character**: summing $\Theta_{\pi_S}(t)$ over
all $\binom{p+q}{p}$ chambers in $\Pi_\varphi(U(p, q))$ equals $(-1)^{pq} \chi_{F_\lambda}(t)$
on every regular compact torus element `t`. -/
theorem sum_discreteSeriesCharacter_eq_weylChar (p q : ℕ) (a : ArchimedeanHCParam (p + q))
    {t : Fin (p + q) → ℂˣ} (ht : Function.Injective t) :
    ∑ S : DiscreteSeriesChamber p q, discreteSeriesCharacter p q a S t =
      ((-1 : ℂ) ^ (p * q)) *
        (TauCeti.rationalWeylFDRep ℂ (p + q) a.toDominantWeight).character (TauCeti.diagGL t) := by
  rw [TauCeti.char_rationalWeylFDRep_diagGL_eq_div a.toDominantWeight ht, TauCeti.glWeylNum_def,
    Matrix.det_apply]
  simp only [discreteSeriesCharacter]
  rw [← Finset.sum_div, ← mul_div_assoc]
  congr 1
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp (weylGroupEquivChamberProd p q).symm]
  refine Finset.sum_congr rfl fun ⟨S, wp, wq⟩ _ ↦ ?_
  rw [weylGroupEquivChamberProd_symm_apply]
  have hsign : ((Equiv.Perm.sign (kostantPerm S * Equiv.Perm.finSumPerm wp wq) : ℤ) : ℂ) =
      ((Equiv.Perm.sign (kostantPerm S) : ℤ) : ℂ) *
        ((Equiv.Perm.sign wp : ℤ) : ℂ) * ((Equiv.Perm.sign wq : ℤ) : ℂ) := by
    rw [map_mul, Equiv.Perm.sign_finSumPerm]
    push_cast
    ring
  have hprod :
      ∏ j : Fin (p + q),
        TauCeti.glAlternantMatrix (p + q) (a.toDominantWeight.1 + TauCeti.glRho (p + q)) t
          ((kostantPerm S * Equiv.Perm.finSumPerm wp wq) j) j =
      ∏ j : Fin (p + q),
        ((t j ^ a.shiftedInt ((kostantPerm S * Equiv.Perm.finSumPerm wp wq) j) : ℂˣ) : ℂ) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [TauCeti.glAlternantMatrix_apply, Pi.add_apply,
      ArchimedeanHCParam.toDominantWeight_add_glRho]
  rw [Units.smul_def, zsmul_eq_mul, hsign, hprod]
  ring

/-- The **stable character** of the discrete-series $L$-packet $\Pi_\varphi(U(p, q))$. -/
noncomputable def stableDiscreteSeriesChar (p q : ℕ) (a : ArchimedeanHCParam (p + q))
    (t : Fin (p + q) → ℂˣ) : ℂ :=
  ∑ S : DiscreteSeriesChamber p q, discreteSeriesCharacter p q a S t

theorem stableDiscreteSeriesChar_def (p q : ℕ) (a : ArchimedeanHCParam (p + q))
    (t : Fin (p + q) → ℂˣ) :
    stableDiscreteSeriesChar p q a t =
      ∑ S : DiscreteSeriesChamber p q, discreteSeriesCharacter p q a S t := (rfl)

/-- The stable character of $\Pi_\varphi(U(p, q))$ is invariant under the full Weyl group
$W_G = S_{p+q}$ on all regular torus elements. -/
theorem stableDiscreteSeriesChar_perm (p q : ℕ) (a : ArchimedeanHCParam (p + q))
    {t : Fin (p + q) → ℂˣ} (ht : Function.Injective t) (σ : Equiv.Perm (Fin (p + q))) :
    stableDiscreteSeriesChar p q a (t ∘ σ) = stableDiscreteSeriesChar p q a t := by
  rw [stableDiscreteSeriesChar, stableDiscreteSeriesChar,
    sum_discreteSeriesCharacter_eq_weylChar p q a (ht.comp σ.injective),
    sum_discreteSeriesCharacter_eq_weylChar p q a ht]
  congr 1
  rw [TauCeti.char_rationalWeylFDRep_diagGL_eq_div a.toDominantWeight (ht.comp σ.injective),
    TauCeti.char_rationalWeylFDRep_diagGL_eq_div a.toDominantWeight ht]
  have hnum : TauCeti.glWeylNum (p + q) a.toDominantWeight.1 (t ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * TauCeti.glWeylNum (p + q) a.toDominantWeight.1 t := by
    rw [TauCeti.glWeylNum_def, TauCeti.glWeylNum_def]
    have hmat : TauCeti.glAlternantMatrix (p + q)
        (a.toDominantWeight.1 + TauCeti.glRho (p + q)) (t ∘ σ) =
        (TauCeti.glAlternantMatrix (p + q)
          (a.toDominantWeight.1 + TauCeti.glRho (p + q)) t).submatrix id σ := by
      ext i j; rfl
    rw [hmat, Matrix.det_permute']
  have hden : TauCeti.glWeylDenom (p + q) (t ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * TauCeti.glWeylDenom (p + q) t := by
    rw [TauCeti.glWeylDenom_def, TauCeti.glWeylDenom_def]
    have hmat : TauCeti.glAlternantMatrix (p + q) (TauCeti.glRho (p + q)) (t ∘ σ) =
        (TauCeti.glAlternantMatrix (p + q) (TauCeti.glRho (p + q)) t).submatrix id σ := by
      ext i j; rfl
    rw [hmat, Matrix.det_permute']
  have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hnum, hden, mul_div_mul_left _ _ hsign_ne]

/-- The middle cohomological degree $q(U(p, q)) = p q = \frac{1}{2} \dim_{\mathbb{R}}
(U(p, q) / (U(p) \times U(q)))$ of the discrete series of $U(p, q)$. -/
def eulerPoincareDegree (p q : ℕ) : ℕ := p * q

@[simp, grind =]
theorem eulerPoincareDegree_def (p q : ℕ) : eulerPoincareDegree p q = p * q := (rfl)

/-- The Euler-Poincar\'e characteristic $\chi_{\mathrm{EP}}(\pi_S \otimes F_\lambda^\vee) =
(-1)^{pq}$ of each discrete-series representation $\pi_S \in \Pi_\varphi(U(p, q))$. -/
def eulerPoincareTrace (p q : ℕ) : ℤ := (-1 : ℤ) ^ (eulerPoincareDegree p q)

/-- **Euler-Poincar\'e trace identity**: summing the Euler-Poincar\'e trace over the entire
discrete-series $L$-packet $\Pi_\varphi(U(p, q))$ yields $(-1)^{pq} \binom{p+q}{p}$. -/
theorem sum_eulerPoincareTrace_packet (p q : ℕ) :
    ∑ _S : DiscreteSeriesChamber p q, eulerPoincareTrace p q =
      ((-1 : ℤ) ^ (p * q)) * (Nat.choose (p + q) p : ℤ) := by
  rw [Finset.sum_const, Finset.card_univ, card_discreteSeriesChamber, nsmul_eq_mul, mul_comm,
    eulerPoincareTrace, eulerPoincareDegree]

/-- The Clozel-Labesse normalized Euler-Poincar\'e packet trace
$\binom{p+q}{p}^{-1} \sum_{\pi \in \Pi_\varphi} \chi_{\mathrm{EP}}(\pi \otimes F_\lambda^\vee)
= (-1)^{pq}$. -/
theorem clozelLabesse_normalized_eulerPoincareTrace (p q : ℕ) :
    ((Nat.choose (p + q) p : ℚ)⁻¹) *
      ∑ _S : DiscreteSeriesChamber p q, (eulerPoincareTrace p q : ℚ) =
      ((-1 : ℚ) ^ (p * q)) := by
  have hpos : 0 < Nat.choose (p + q) p := Nat.choose_pos (Nat.le_add_right p q)
  have hne : (Nat.choose (p + q) p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hsum : ∑ _S : DiscreteSeriesChamber p q, (eulerPoincareTrace p q : ℚ) =
      ((-1 : ℚ) ^ (p * q)) * (Nat.choose (p + q) p : ℚ) := by
    have hz := congrArg (Int.cast (R := ℚ)) (sum_eulerPoincareTrace_packet p q)
    simpa using hz
  rw [hsum]
  field_simp [hne]

/-- The norm-one complex phase homomorphism $z \mapsto z / |z|$ on $\mathbb{C}^\times$. -/
noncomputable def complexPhaseHom : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) (by
    apply div_ne_zero z.ne_zero
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))
  map_one' := by ext; simp
  map_mul' z₁ z₂ := by
    ext
    simp only [Units.val_mul, Units.val_mk0, norm_mul, Complex.ofReal_mul]
    ring

@[simp, grind =]
theorem complexPhaseHom_val (z : ℂˣ) :
    (complexPhaseHom z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ) := (rfl)

/-- The complex Hilbert 90 norm map $z \mapsto z / \bar z$ from $\mathbb{C}^\times$ into
$\mathbb{C}^\times$ (landing in $S^1$). -/
noncomputable def complexNormMap : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 ((z : ℂ) / starRingEnd ℂ (z : ℂ))
    (div_ne_zero z.ne_zero (by simp [z.ne_zero]))
  map_one' := by ext; simp
  map_mul' z₁ z₂ := by
    ext
    simp only [Units.val_mul, Units.val_mk0, map_mul]
    ring

@[simp, grind =]
theorem complexNormMap_val (z : ℂˣ) :
    (complexNormMap z : ℂ) = (z : ℂ) / starRingEnd ℂ (z : ℂ) := (rfl)

theorem complexNormMap_eq_complexPhaseHom_sq (z : ℂˣ) :
    complexNormMap z = complexPhaseHom z ^ 2 := by
  ext
  simp only [complexNormMap_val, Units.val_pow_eq_pow_val, complexPhaseHom_val]
  have hnorm : (‖(z : ℂ)‖ : ℂ) ^ 2 = (z : ℂ) * starRingEnd ℂ (z : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hne : starRingEnd ℂ (z : ℂ) ≠ 0 := by simp [z.ne_zero]
  have hne2 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)
  rw [div_pow, hnorm]
  field_simp [hne, z.ne_zero]

/-- The Weil group character $\chi_{a_i}(z) = (z / |z|)^{2 a_i} = z^{a_i} \bar z^{-a_i}$ of
$W_{\mathbb{C}} = \mathbb{C}^\times$ attached to the $i$-th coordinate of a regular half-integral
Harish-Chandra parameter `a : ArchimedeanHCParam n`. -/
noncomputable def archimedeanWeilChar {n : ℕ} (a : ArchimedeanHCParam n) (i : Fin n) :
    ℂˣ →* ℂˣ :=
  (zpowGroupHom (a.twiceInt i)).comp complexPhaseHom

@[simp, grind =]
theorem archimedeanWeilChar_val {n : ℕ} (a : ArchimedeanHCParam n) (i : Fin n) (z : ℂˣ) :
    (archimedeanWeilChar a i z : ℂ) = ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (a.twiceInt i) := by
  simp [archimedeanWeilChar]

/-- Every constituent character $\chi_{a_i}$ of $\mathrm{BC}_\infty(\varphi)$ is
**conjugate-self-dual**: $\chi_{a_i}(\bar z) = \chi_{a_i}(z)^{-1}$. -/
theorem archimedeanWeilChar_conj_self_dual {n : ℕ} (a : ArchimedeanHCParam n) (i : Fin n)
    (z : ℂˣ) :
    archimedeanWeilChar a i (Units.map (starRingEnd ℂ).toMonoidHom z) =
      (archimedeanWeilChar a i z)⁻¹ := by
  ext
  have hval :
      ((Units.map (starRingEnd ℂ).toMonoidHom z : ℂˣ) : ℂ) = starRingEnd ℂ (z : ℂ) := rfl
  rw [archimedeanWeilChar_val, hval, Complex.norm_conj, Units.val_inv_eq_inv_val,
    archimedeanWeilChar_val, ← _root_.inv_zpow]
  congr 1
  have hnorm : (‖(z : ℂ)‖ : ℂ) ^ 2 = (z : ℂ) * starRingEnd ℂ (z : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hne : (‖(z : ℂ)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)
  rw [inv_div]
  field_simp [hne, z.ne_zero]
  exact (mul_comm _ _).trans hnorm.symm

/-- **Exact parity sign on $\mathbb{R}^\times$**: evaluating $\chi_{a_i}$ at
$-1 \in \mathbb{R}^\times$ gives the conjugate self-duality sign $(-1)^{n-1}$ ($+1$
conjugate-orthogonal for odd $n$, $-1$ conjugate-symplectic for even $n$). -/
theorem archimedeanWeilChar_neg_one {n : ℕ} (hn : 1 ≤ n) (a : ArchimedeanHCParam n) (i : Fin n) :
    (archimedeanWeilChar a i (-1 : ℂˣ) : ℂ) = (conjugateSelfDualSign n : ℂ) := by
  rw [archimedeanWeilChar_val]
  simp only [Units.val_neg, Units.val_one, norm_neg, norm_one, Complex.ofReal_one, div_one]
  exact a.neg_one_zpow_twiceInt i hn

/-- Restriction of $\chi_{a_i}$ to any nonzero real number $r \in \mathbb{R}^\times$:
$\chi_{a_i}(r) = 1$ if $r > 0$ and $\chi_{a_i}(r) = (-1)^{n-1}$ if $r < 0$. -/
theorem archimedeanWeilChar_real {n : ℕ} (hn : 1 ≤ n) (a : ArchimedeanHCParam n) (i : Fin n)
    (r : ℝˣ) :
    (archimedeanWeilChar a i (Units.map Complex.ofRealHom.toMonoidHom r) : ℂ) =
      if (0 : ℝ) < (r : ℝ) then 1 else (conjugateSelfDualSign n : ℂ) := by
  rw [archimedeanWeilChar_val]
  have hval : ((Units.map Complex.ofRealHom.toMonoidHom r : ℂˣ) : ℂ) = ((r : ℝ) : ℂ) := rfl
  rw [hval, Complex.norm_real, Real.norm_eq_abs]
  split_ifs with hr
  · rw [abs_of_pos hr, div_self (Complex.ofReal_ne_zero.mpr hr.ne'), one_zpow]
  · have hneg : (r : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hr) r.ne_zero
    rw [abs_of_neg hneg, Complex.ofReal_neg, div_neg,
      div_self (Complex.ofReal_ne_zero.mpr hneg.ne)]
    exact a.neg_one_zpow_twiceInt i hn

/-- The **twisted character** of the cohomological induced representation
$\mathrm{BC}_\infty(\varphi)$ of $\mathrm{GL}_n(\mathbb{C})$ at a $\theta$-regular diagonal
element $\delta = \mathrm{diag}(z_0, \dots, z_{n-1})$, evaluated through the norm map
$t_j = z_j / \bar z_j$. -/
noncomputable def archimedeanBaseChangeTwistedChar {n : ℕ} (a : ArchimedeanHCParam n)
    (z : Fin n → ℂˣ) : ℂ :=
  (TauCeti.rationalWeylFDRep ℂ n a.toDominantWeight).character
    (TauCeti.diagGL (fun j ↦ complexNormMap (z j)))

theorem archimedeanBaseChangeTwistedChar_def {n : ℕ} (a : ArchimedeanHCParam n)
    (z : Fin n → ℂˣ) :
    archimedeanBaseChangeTwistedChar a z =
      (TauCeti.rationalWeylFDRep ℂ n a.toDominantWeight).character
        (TauCeti.diagGL (fun j ↦ complexNormMap (z j))) := (rfl)

/-- **Exact archimedean twisted character matching**: on every $\theta$-regular diagonal torus
element $z : \mathrm{Fin}(p + q) \to \mathbb{C}^\times$ (whose norms $z_j / \bar z_j$ are
distinct), the twisted character of $\mathrm{BC}_\infty(\varphi)$ matches the signed stable
character of the discrete-series $L$-packet $\Pi_\varphi(U(p, q))$. -/
theorem archimedeanBaseChangeTwistedChar_eq_stableSum (p q : ℕ)
    (a : ArchimedeanHCParam (p + q)) {z : Fin (p + q) → ℂˣ}
    (hz : Function.Injective fun j ↦ complexNormMap (z j)) :
    archimedeanBaseChangeTwistedChar a z =
      ((-1 : ℂ) ^ (p * q)) * stableDiscreteSeriesChar p q a (fun j ↦ complexNormMap (z j)) := by
  rw [archimedeanBaseChangeTwistedChar, stableDiscreteSeriesChar,
    sum_discreteSeriesCharacter_eq_weylChar p q a hz, ← _root_.mul_assoc, ← pow_add, ← two_mul,
    pow_mul]
  norm_num

end ArchimedeanLPacket

end ConjugateSelfDualBaseChange
