module
public import PaperLib.NumberTheory.Automorphic.RankinUnfolding.MirabolicEisenstein
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
/-!
# Cuspidal Rectangular Rankin–Selberg Unfolding and All-Rank Cauchy Local Zeta Identity

Mirabolic tower Fourier–Whittaker expansion, rectangular Rankin–Selberg projection unfolding for
all $n > m \ge 1$, rank-$2$ cusp-form and non-cuspidal boundary witnesses, and the unramified
Casselman–Shalika / Cauchy Euler-factor identity for all $n \ge m \ge 1$, following H. Jacquet and
J. A. Shalika (1981), *Amer. J. Math.* 103, 499–558 (§2–§4), and J. W. Cogdell (2004), *Fields
Inst. Monogr.* 20, 1–96 (Lectures 3–5).
-/
@[expose] public section
open Complex Finset MeasureTheory
open scoped Matrix
namespace NumberTheory.Automorphic.RectangularRankin
/-! ### 3. Mirabolic Tower Fourier Expansion and Rectangular Projection Unfolding -/
/-- Split étale group $\mathrm{GL}_n(F \times F) \simeq \mathrm{GL}_n(F) \times \mathrm{GL}_n(F)$,
additive character $\psi_A(a_1, a_2) = \psi(a_2 - a_1)$, and rectangular block lift. -/
abbrev EtaleGL (F : Type*) [CommRing F] (n : ℕ) : Type _ := GL (Fin n) F × GL (Fin n) F
/-- Antidiagonal additive character $\psi_A(a_1, a_2) = \psi(a_2 - a_1)$ on $F \times F$. -/
def etaleChar {F : Type*} [AddCommGroup F] (ψ : AddChar F ℂ) : AddChar (F × F) ℂ where
  toFun a := ψ (a.2 - a.1)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    change ψ ((a.2 + b.2) - (a.1 + b.1)) = ψ (a.2 - a.1) * ψ (b.2 - b.1)
    rw [add_sub_add_comm, AddChar.map_add_eq_mul]
/-- Diagonal rational embedding $\Delta_n : \mathrm{GL}_n(F) \to \mathrm{GL}_n(F) \times
  \mathrm{GL}_n(F)$. -/
def glDiag {F : Type*} [CommRing F] {n : ℕ} : GL (Fin n) F →* EtaleGL F n where
  toFun γ := (γ, γ)
  map_one' := rfl
  map_mul' _ _ := rfl
/-- Second-component local inclusion $j_n : \mathrm{GL}_n(F) \to \mathrm{GL}_n(F) \times
  \mathrm{GL}_n(F)$. -/
def glRight {F : Type*} [CommRing F] {n : ℕ} : GL (Fin n) F →* EtaleGL F n where
  toFun u := (1, u)
  map_one' := rfl
  map_mul' _ _ := Prod.ext (one_mul 1).symm rfl
/-- Rectangular block embedding $\tilde{\iota}_{n,m}$ on split etale general linear groups. -/
def etaleEmbed {F : Type*} [CommRing F] {n m : ℕ} (hmn : m ≤ n) : EtaleGL F m →* EtaleGL F n where
  toFun g := (rectEmbed hmn g.1, rectEmbed hmn g.2)
  map_one' := Prod.ext (map_one _) (map_one _)
  map_mul' a b := Prod.ext (map_mul _ a.1 b.1) (map_mul _ a.2 b.2)
@[scoped simp] lemma etaleEmbed_refl {F : Type*} [CommRing F] {m : ℕ} (h : EtaleGL F m) :
    etaleEmbed le_rfl h = h := Prod.ext (rectEmbed_refl h.1) (rectEmbed_refl h.2)
/-- Left-$\mathrm{GL}_n(F)$-automorphy and horospherical cuspidality on `EtaleGL F n`. -/
def IsEtaleAutomorphic {F : Type*} [CommRing F] {n : ℕ} (φ : EtaleGL F n → ℂ) : Prop :=
  ∀ (γ : GL (Fin n) F) (g : EtaleGL F n), φ (glDiag γ * g) = φ g
theorem isEtaleAutomorphic_const {F : Type*} [CommRing F] {n : ℕ} (c : ℂ) :
    IsEtaleAutomorphic (F := F) (n := n) (fun _ ↦ c) := fun _ _ ↦ rfl
theorem isEtaleAutomorphic_relQuot {F : Type*} [CommRing F] {n : ℕ} (f : GL (Fin n) F → ℂ) :
    IsEtaleAutomorphic (fun g : EtaleGL F n ↦ f (g.1⁻¹ * g.2)) := fun _ _ ↦ by
  simp [glDiag, mul_assoc]
/-- Vanishing of constant terms along all proper horospherical radicals $V_{n,r}(F)$ ($1 \le r
  < n$). -/
def IsHorosphericalCuspidal {F : Type*} [CommRing F] {n : ℕ}
    (φ : EtaleGL F n → ℂ) : Prop := ∀ r : ℕ, 1 ≤ r → r < n → ∀ g : EtaleGL F n,
    ∑' v : horosphericalSubgroup F n r, φ (glRight v.1 * g) = 0
theorem isHorosphericalCuspidal_rank_one {F : Type*} [CommRing F]
    (φ : EtaleGL F 1 → ℂ) : IsHorosphericalCuspidal φ :=
  fun _ hr1 hrlt ↦ absurd (lt_of_le_of_lt hr1 hrlt) (lt_irrefl 1)
theorem isHorosphericalCuspidal_zero {F : Type*} [CommRing F] (n : ℕ) :
    IsHorosphericalCuspidal (0 : EtaleGL F n → ℂ) := fun _ _ _ _ ↦ by simp
/-- Partial $(n, m)$-radical Whittaker projection, full Whittaker function, and pairings. -/
noncomputable def radicalWhittakerProj {F : Type*} [CommRing F] (n m : ℕ)
    (ψ : AddChar F ℂ) (φ : EtaleGL F n → ℂ) (g : EtaleGL F n) : ℂ :=
  (Nat.card (rectRadicalSubgroup F n m) : ℂ)⁻¹ *
    ∑' u : rectRadicalSubgroup F n m, φ (glRight u.1 * g) * whittakerChar n (-ψ) ⟨u.1, u.2.1⟩
/-- Full Whittaker transform normalized by $|N_n(F)|^{-1}$ on `EtaleGL F n`. -/
noncomputable def fullWhittaker {F : Type*} [CommRing F] (n : ℕ)
    (ψ : AddChar F ℂ) (φ : EtaleGL F n → ℂ) (g : EtaleGL F n) : ℂ :=
  (Nat.card (upperUnipotentSubgroup F n) : ℂ)⁻¹ *
    ∑' u : upperUnipotentSubgroup F n, φ (glRight u.1 * g) * whittakerChar n (-ψ) u
/-- Global $(n, m)$-rectangular Rankin--Selberg pairing ($m < n$). -/
noncomputable def rectGlobalPairing {F : Type*} [CommRing F] {n m : ℕ}
    (hmn : m < n) (ψ : AddChar F ℂ) (ω : EtaleGL F m → ℂ)
    (φ₁ : EtaleGL F n → ℂ) (φ₂ : EtaleGL F m → ℂ) : ℂ :=
  ((Nat.card (upperUnipotentSubgroup F m) * Nat.card (GL (Fin m) F) : ℕ) : ℂ)⁻¹ *
    ∑' h : EtaleGL F m,
      radicalWhittakerProj n (m + 1) ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) * φ₂ h * ω h
/-- Unfolded Whittaker Rankin--Selberg pairing over `EtaleGL F m` ($m \le n$). -/
noncomputable def rectWhittakerPairing {F : Type*} [CommRing F] {n m : ℕ}
    (hmn : m ≤ n) (ω : EtaleGL F m → ℂ) (W₁ : EtaleGL F n → ℂ) (W₂ : EtaleGL F m → ℂ) : ℂ :=
  ((Nat.card (upperUnipotentSubgroup F m) ^ 2 : ℕ) : ℂ)⁻¹ *
    ∑' g : EtaleGL F m, W₁ (etaleEmbed hmn g) * W₂ g * ω g
private lemma bottomBasisVec_apply (F : Type*) [Zero F] [One F] {n : ℕ} (j : Fin n) :
    bottomBasisVec F n j = if j.val + 1 = n then 1 else 0 := rfl
private lemma radicalWhittakerProj_eq_sum {F : Type*} [CommRing F] (n m : ℕ)
    [Fintype (rectRadicalSubgroup F n m)] (ψ : AddChar F ℂ) (φ : EtaleGL F n → ℂ)
    (g : EtaleGL F n) :
    radicalWhittakerProj n m ψ φ g = (Fintype.card (rectRadicalSubgroup F n m) : ℂ)⁻¹ *
      ∑ u : rectRadicalSubgroup F n m, φ (glRight u.1 * g) * whittakerChar n (-ψ) ⟨u.1, u.2.1⟩ := by
  rw [radicalWhittakerProj, Nat.card_eq_fintype_card, tsum_fintype]
private lemma fullWhittaker_eq_sum {F : Type*} [CommRing F] (n : ℕ)
    [Fintype (upperUnipotentSubgroup F n)] (ψ : AddChar F ℂ) (φ : EtaleGL F n → ℂ)
    (g : EtaleGL F n) : fullWhittaker n ψ φ g = (Fintype.card (upperUnipotentSubgroup F n) : ℂ)⁻¹ *
      ∑ u : upperUnipotentSubgroup F n, φ (glRight u.1 * g) * whittakerChar n (-ψ) u := by
  rw [fullWhittaker, Nat.card_eq_fintype_card, tsum_fintype]
private lemma radicalWhittakerProj_self {F : Type*} [CommRing F] [Finite F] (n : ℕ)
    (ψ : AddChar F ℂ) (φ : EtaleGL F n → ℂ) (g : EtaleGL F n) :
    radicalWhittakerProj n n ψ φ g = φ g := by
  classical
  cases nonempty_fintype F
  rw [radicalWhittakerProj_eq_sum]
  have h1 : ∀ x : rectRadicalSubgroup F n n, x = 1 := fun x ↦
    Subtype.ext (Subgroup.mem_bot.mp (rectRadicalSubgroup_self_eq_bot F n ▸ x.2))
  have huniv : (univ : Finset (rectRadicalSubgroup F n n)) = {1} := by
    ext x
    simp [h1 x]
  have hw1 : whittakerChar n (-ψ) ⟨(1 : rectRadicalSubgroup F n n).1,
      (1 : rectRadicalSubgroup F n n).2.1⟩ = 1 := map_one _
  rw [Fintype.card_eq_one_iff.mpr ⟨1, h1⟩, huniv, sum_singleton, hw1]
  simp
private lemma superdiagTrace_conj_mirabolic {F : Type*} [CommRing F] {n m : ℕ} (hmn : m ≤ n)
    {p : GL (Fin m) F} (hp : p ∈ mirabolicSubgroup F m) (u : rectRadicalSubgroup F n m) :
    superdiagTrace (MulAut.conj (rectEmbed hmn p) u.1).val = superdiagTrace u.1.val := by
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with hlt
  · change (rectDiagMatrix n p.val * u.1.val * rectDiagMatrix n (p⁻¹).val) i ⟨i.val + 1, hlt⟩ = _
    rw [conj_rectEmbed_val_apply hmn p u.2]
    by_cases hi : i.val < m
    · by_cases hi1 : i.val + 1 < m
      · have hne : i ≠ ⟨i.val + 1, hlt⟩ := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self i.val))
        simp [hi, hi1, u.2.2 i ⟨i.val + 1, hlt⟩ hi hi1, hne]
      · have him : i.val + 1 = m := by omega
        simp only [hi, hi1, ↓reduceDIte, ↓reduceIte]
        have hrow : ∀ k : Fin m, p.val ⟨i.val, hi⟩ k = bottomBasisVec F m k := fun k ↦ by
          have hvec := congrFun hp k
          rw [Matrix.vecMul, dotProduct, sum_eq_single ⟨i.val, hi⟩] at hvec
          · simpa [bottomBasisVec_apply, him] using hvec
          · intro s _ hsi
            have hsv : s.val ≠ i.val := Fin.val_ne_of_ne hsi
            simp [bottomBasisVec_apply, show s.val + 1 ≠ m by omega]
          · exact fun hm ↦ absurd (mem_univ _) hm
        simp_rw [hrow]
        rw [sum_eq_single ⟨i.val, hi⟩]
        · simp [bottomBasisVec_apply, him]
        · intro k _ hki
          have hkv : k.val ≠ i.val := Fin.val_ne_of_ne hki
          simp [bottomBasisVec_apply, show k.val + 1 ≠ m by omega]
        · exact fun hm ↦ absurd (mem_univ _) hm
    · simp [hi]
  · rfl
private lemma radicalWhittakerProj_mirabolic_diag_inv {F : Type*} [CommRing F] [Finite F]
    {n m : ℕ} (hmn : m ≤ n) (ψ : AddChar F ℂ) {φ : EtaleGL F n → ℂ}
    (hφ : IsEtaleAutomorphic φ) {p : GL (Fin m) F} (hp : p ∈ mirabolicSubgroup F m)
    (g : EtaleGL F n) : radicalWhittakerProj n m ψ φ (etaleEmbed hmn (glDiag p) * g) =
      radicalWhittakerProj n m ψ φ g := by
  classical
  cases nonempty_fintype F
  rw [radicalWhittakerProj_eq_sum, radicalWhittakerProj_eq_sum]
  congr 1
  let e : rectRadicalSubgroup F n m ≃ rectRadicalSubgroup F n m :=
    ⟨fun u ↦ ⟨MulAut.conj (rectEmbed hmn p) u.1, rectEmbed_conj_mem_rectRadicalSubgroup hmn p u.2⟩,
     fun u ↦ ⟨MulAut.conj (rectEmbed hmn p⁻¹) u.1,
       rectEmbed_conj_mem_rectRadicalSubgroup hmn p⁻¹ u.2⟩,
     fun _ ↦ Subtype.ext (by simp [MulAut.conj_apply, map_inv, mul_assoc]),
     fun _ ↦ Subtype.ext (by simp [MulAut.conj_apply, map_inv, mul_assoc])⟩
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun u _ ↦ ?_
  have hconj : glRight (e u).1 * (etaleEmbed hmn (glDiag p) * g) =
      glDiag (rectEmbed hmn p) * (glRight u.1 * g) :=
    Prod.ext (by simp [e, glRight, glDiag, etaleEmbed])
      (by simp [e, glRight, glDiag, etaleEmbed, MulAut.conj_apply, mul_assoc])
  have hch : whittakerChar n (-ψ) ⟨(e u).1, (e u).2.1⟩ = whittakerChar n (-ψ) ⟨u.1, u.2.1⟩ :=
    congrArg (-ψ) (superdiagTrace_conj_mirabolic hmn hp u)
  rw [hconj, hφ (rectEmbed hmn p), hch]
private def truncSuperdiagTrace {R : Type*} [AddCommMonoid R] {n : ℕ} (r : ℕ)
    (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i : Fin n, if h : r ≤ i.val ∧ i.val + 1 < n then M i ⟨i.val + 1, h.2⟩ else 0
/-- Vanishing of the $U_{r+1, r}$-zero mode of $W^{(n, r+1)}_{\varphi, \psi}$ (Cogdell 2004,
Lecture 3, Lemma 3.1). -/
theorem radicalWhittakerProj_zero_mode_eq_zero {F : Type*} [CommRing F] [Fintype F] {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r + 1 ≤ n) (ψ : AddChar F ℂ) {φ : EtaleGL F n → ℂ}
    (hcusp : IsHorosphericalCuspidal φ) (g : EtaleGL F n) : ∑ v : Fin r → F,
      radicalWhittakerProj n (r + 1) ψ φ
        (etaleEmbed hrn (glRight (mirabolicRadVec v)) * g) = 0 := by
  classical
  simp_rw [radicalWhittakerProj_eq_sum]
  rw [← mul_sum, mul_eq_zero]
  right
  have hprod_sum : (∑ v : Fin r → F, ∑ u : rectRadicalSubgroup F n (r + 1),
      φ (glRight u.1 * (etaleEmbed hrn (glRight (mirabolicRadVec v)) * g)) *
        whittakerChar n (-ψ) ⟨u.1, u.2.1⟩) = ∑ p : rectRadicalSubgroup F n (r + 1) × (Fin r → F),
        φ (glRight p.1.1 * (etaleEmbed hrn (glRight (mirabolicRadVec p.2)) * g)) *
          whittakerChar n (-ψ) ⟨p.1.1, p.1.2.1⟩ := by
    rw [Fintype.sum_prod_type, sum_comm]
  rw [hprod_sum, ← Equiv.sum_comp (rectRadicalStepEquiv F hrn).symm]
  have hterm : ∀ u : rectRadicalSubgroup F n r, (let p := (rectRadicalStepEquiv F hrn).symm u
       φ (glRight p.1.1 * (etaleEmbed hrn (glRight (mirabolicRadVec p.2)) * g)) *
         whittakerChar n (-ψ) ⟨p.1.1, p.1.2.1⟩) =
        φ (glRight u.1 * g) * (-ψ) (truncSuperdiagTrace r u.1.val) := fun u ↦ by
    set p := (rectRadicalStepEquiv F hrn).symm u
    have hp : p.1.1 * rectEmbed hrn (mirabolicRadVec p.2) = u.1 :=
      congrArg Subtype.val ((rectRadicalStepEquiv F hrn).apply_symm_apply u)
    have hgl : glRight p.1.1 * (etaleEmbed hrn (glRight (mirabolicRadVec p.2)) * g) =
        glRight u.1 * g :=
      Prod.ext (by simp [glRight, etaleEmbed]) (by simp [glRight, etaleEmbed, ← hp, mul_assoc])
    have htr : superdiagTrace p.1.1.val = truncSuperdiagTrace r u.1.val := by
      rw [← hp]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hlt : i.val + 1 < n
      · by_cases hir : r ≤ i.val
        · simp only [hlt, hir, and_self, ↓reduceDIte]
          change p.1.1.val i ⟨i.val + 1, hlt⟩ =
            (p.1.1.val * rectDiagMatrix n (mirabolicRadMat p.2)) i ⟨i.val + 1, hlt⟩
          rw [mul_rectDiagMatrix_apply hrn]
          simp [show ¬ (i.val + 1 < r + 1) by omega]
        · simp only [hlt, hir, false_and, ↓reduceDIte]
          have hne : i ≠ ⟨i.val + 1, hlt⟩ :=
            Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self i.val))
          exact (p.1.2.2 i ⟨i.val + 1, hlt⟩ (Nat.lt_succ_of_lt (not_le.mp hir))
            (Nat.succ_lt_succ (not_le.mp hir))).trans (by simp [hne])
      · simp [hlt]
    dsimp only
    rw [hgl]
    exact congrArg (φ (glRight u.1 * g) * ·) (congrArg (-ψ) htr)
  simp_rw [hterm]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero
    (α := horosphericalSubgroup F n r))) ?_
  rw [mul_zero, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  have hshift : ∀ w : horosphericalSubgroup F n r,
      ∑ u : rectRadicalSubgroup F n r, φ (glRight u.1 * g) * (-ψ) (truncSuperdiagTrace r u.1.val) =
      ∑ u : rectRadicalSubgroup F n r,
        φ (glRight w.1 * (glRight u.1 * g)) * (-ψ) (truncSuperdiagTrace r u.1.val) := fun w ↦ by
    rw [← Equiv.sum_comp (Equiv.mulLeft ⟨w.1, horosphericalSubgroup_le_rectRadicalSubgroup F n r
      w.2⟩)]
    refine sum_congr rfl fun u _ ↦ ?_
    have htr_w : truncSuperdiagTrace r (w.1.val * u.1.val) = truncSuperdiagTrace r u.1.val := by
      refine sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rw [Matrix.mul_apply, sum_eq_single i]
        · simp [w.2 i i (by omega)]
        · exact fun k _ hki ↦ by simp [w.2 i k (by omega), Ne.symm hki]
        · exact fun hm ↦ absurd (mem_univ i) hm
      · rfl
    change φ (glRight (w.1 * u.1) * g) * (-ψ) (truncSuperdiagTrace r (w.1.val * u.1.val)) = _
    rw [map_mul, mul_assoc, htr_w]
  rw [sum_congr rfl fun w _ ↦ hshift w, sum_comm]
  refine sum_eq_zero fun u _ ↦ ?_
  have hc := hcusp r hr1 (Nat.lt_of_succ_le hrn) (glRight u.1 * g)
  rw [tsum_fintype] at hc
  rw [← sum_mul, hc, zero_mul]
private lemma neg_addChar_ne_one {F : Type*} [AddCommGroup F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    (-ψ) ≠ 1 := fun h1 ↦ hψ (DFunLike.ext _ _ fun x ↦ by
  simpa using congrArg (fun c : AddChar F ℂ ↦ c (-x)) h1)
private lemma dotProduct_addChar_sum_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (ξ : Fin r → F) :
    ∑ v : Fin r → F, ψ (dotProduct ξ v) = if ξ = 0 then (Fintype.card F : ℂ) ^ r else 0 := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp only [hξ, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hξ
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
    let v₀ : Fin r → F := Pi.single j₀ ((ξ j₀)⁻¹ * a)
    have hmul : ψ a * ∑ v : Fin r → F, ψ (dotProduct ξ v) =
        ∑ v : Fin r → F, ψ (dotProduct ξ v) := by
      rw [mul_sum]
      conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft v₀)]
      refine sum_congr rfl fun v _ ↦ ?_
      have hv₀ : dotProduct ξ v₀ = a := by
        dsimp only [v₀]
        rw [dotProduct_single, mul_inv_cancel_left₀ hj₀]
      change ψ a * ψ (dotProduct ξ v) = ψ (dotProduct ξ (v₀ + v))
      rw [dotProduct_add, AddChar.map_add_eq_mul, hv₀]
    exact mul_left_cancel₀ (sub_ne_zero.mpr ha) (by linear_combination hmul)
/-- One-step mirabolic Fourier–Whittaker expansion (Cogdell 2004, Lecture 3, Lemma 3.1). -/
theorem radicalWhittakerProj_step_sum {F : Type*} [Field F] [Finite F] {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r + 1 ≤ n) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {φ : EtaleGL F n → ℂ} (hφ : IsEtaleAutomorphic φ)
    (hcusp : IsHorosphericalCuspidal φ) (g : EtaleGL F n) : HasSum (fun γ : GL (Fin r) F ↦
      radicalWhittakerProj n r ψ φ (etaleEmbed (le_trans (Nat.le_succ r) hrn) (glDiag γ) * g))
      ((Nat.card (mirabolicSubgroup F r) : ℂ) * radicalWhittakerProj n (r + 1) ψ φ g) := by
  classical
  cases nonempty_fintype F
  rw [Nat.card_eq_fintype_card]
  suffices hsum : (Fintype.card (mirabolicSubgroup F r) : ℂ) *
      radicalWhittakerProj n (r + 1) ψ φ g = ∑ γ : GL (Fin r) F,
        radicalWhittakerProj n r ψ φ (etaleEmbed (le_trans (Nat.le_succ r) hrn) (glDiag γ) * g) by
    rw [hsum]
    exact hasSum_fintype _
  let Fg : (Fin r → F) → ℂ := fun v ↦
    radicalWhittakerProj n (r + 1) ψ φ (etaleEmbed hrn (glRight (mirabolicRadVec v)) * g)
  have hFg0 : Fg 0 = radicalWhittakerProj n (r + 1) ψ φ g := by
    dsimp only [Fg]
    rw [mirabolicRadVec_zero, map_one, map_one, one_mul]
  have hcard_ne : ((Fintype.card F : ℂ) ^ r) ≠ 0 :=
    pow_ne_zero r (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hneg := neg_addChar_ne_one hψ
  have hFour : Fg 0 = ∑ ξ ∈ univ.erase (0 : Fin r → F),
      ((Fintype.card F : ℂ) ^ r)⁻¹ * ∑ v : Fin r → F, Fg v * (-ψ) (dotProduct ξ v) := by
    have hall : Fg 0 = ((Fintype.card F : ℂ) ^ r)⁻¹ *
        ∑ ξ : Fin r → F, ∑ v : Fin r → F, Fg v * (-ψ) (dotProduct ξ v) := by
      rw [sum_comm]
      have h1 : ∀ v : Fin r → F, ∑ ξ : Fin r → F, Fg v * (-ψ) (dotProduct ξ v) =
          Fg v * if v = 0 then (Fintype.card F : ℂ) ^ r else 0 := fun v ↦ by
        rw [← mul_sum]
        simpa [dotProduct_comm] using congrArg (Fg v * ·) (dotProduct_addChar_sum_ite hneg v)
      simp_rw [h1, mul_ite, mul_zero, Fintype.sum_ite_eq', mul_comm (Fg 0),
        inv_mul_cancel_left₀ hcard_ne]
    rw [hall, ← add_sum_erase univ _ (mem_univ (0 : Fin r → F))]
    have hz : ∑ v : Fin r → F, Fg v * (-ψ) (dotProduct 0 v) = 0 := by
      simpa [Fg] using radicalWhittakerProj_zero_mode_eq_zero hr1 hrn ψ hcusp g
    rw [hz, zero_add, mul_sum]
  have hmode : ∀ γ : GL (Fin r) F, ((Fintype.card F : ℂ) ^ r)⁻¹ *
        ∑ v : Fin r → F, Fg v * (-ψ) (dotProduct (Matrix.vecMul (bottomBasisVec F r) γ.val) v) =
      radicalWhittakerProj n r ψ φ (etaleEmbed (le_trans (Nat.le_succ r) hrn) (glDiag γ) * g) :=
    fun γ ↦ by
      let mv : (Fin r → F) ≃ (Fin r → F) := ⟨Matrix.mulVec (γ⁻¹).val, Matrix.mulVec γ.val,
         fun v ↦ by simp [Matrix.mulVec_mulVec], fun v ↦ by simp [Matrix.mulVec_mulVec]⟩
      rw [← Equiv.sum_comp mv]
      have hFg_c : ∀ v : Fin r → F, Fg (Matrix.mulVec (γ⁻¹).val v) =
          radicalWhittakerProj n (r + 1) ψ φ (etaleEmbed hrn (glRight (mirabolicRadVec v)) *
            (etaleEmbed (le_trans (Nat.le_succ r) hrn) (glDiag γ) * g)) := fun v ↦ by
        dsimp only [Fg]
        rw [← radicalWhittakerProj_mirabolic_diag_inv hrn ψ hφ
          (rectEmbed_mem_mirabolicSubgroup (Nat.lt_succ_self r) γ)]
        congr 1
        have hconj1 := rectEmbed_conj_mirabolicRadVec γ (Matrix.mulVec (γ⁻¹).val v)
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at hconj1
        refine Prod.ext ?_ ?_
        · change rectEmbed hrn (rectEmbed (Nat.le_succ r) γ) * (rectEmbed hrn 1 * g.1) =
            rectEmbed hrn 1 * (rectEmbed (le_trans (Nat.le_succ r) hrn) γ * g.1)
          rw [map_one, one_mul, one_mul, rectEmbed_comp]
        · change rectEmbed hrn (rectEmbed (Nat.le_succ r) γ) *
              (rectEmbed hrn (mirabolicRadVec (Matrix.mulVec (γ⁻¹).val v)) * g.2) =
            rectEmbed hrn (mirabolicRadVec v) * (rectEmbed (le_trans (Nat.le_succ r) hrn) γ * g.2)
          have hmul_rad : rectEmbed (Nat.le_succ r) γ *
              mirabolicRadVec (Matrix.mulVec (γ⁻¹).val v) =
              mirabolicRadVec v * rectEmbed (Nat.le_succ r) γ := by
            rw [← hconj1, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
          rw [← mul_assoc, ← map_mul, hmul_rad, map_mul, rectEmbed_comp, mul_assoc]
      have hdot : ∀ v : Fin r → F,
          dotProduct (Matrix.vecMul (bottomBasisVec F r) γ.val) (Matrix.mulVec (γ⁻¹).val v) =
            superdiagTrace (mirabolicRadVec v).val := fun v ↦ by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one,
          superdiagTrace_mirabolicRadVec]
      simp_rw [mv, Equiv.coe_fn_mk, hFg_c, hdot, radicalWhittakerProj_eq_sum]
      have hpull : ∀ v : Fin r → F, ((Fintype.card (rectRadicalSubgroup F n (r + 1)) : ℂ)⁻¹ *
            ∑ u : rectRadicalSubgroup F n (r + 1),
              φ (glRight u.1 * (etaleEmbed hrn (glRight (mirabolicRadVec v)) *
                (etaleEmbed (le_trans (Nat.le_succ r) hrn) (glDiag γ) * g))) *
                whittakerChar n (-ψ) ⟨u.1, u.2.1⟩) *
            (-ψ) (superdiagTrace (mirabolicRadVec v).val) =
          (Fintype.card (rectRadicalSubgroup F n (r + 1)) : ℂ)⁻¹ *
            ∑ u : rectRadicalSubgroup F n (r + 1),
              φ (glRight u.1 * (etaleEmbed hrn (glRight (mirabolicRadVec v)) *
                (etaleEmbed (le_trans (Nat.le_succ r) hrn) (glDiag γ) * g))) *
                whittakerChar n (-ψ) ⟨u.1, u.2.1⟩ *
                (-ψ) (superdiagTrace (mirabolicRadVec v).val) := fun _ ↦ by
        rw [mul_assoc, sum_mul]
      simp_rw [hpull, ← mul_sum]
      have hcard_rad : (Fintype.card (rectRadicalSubgroup F n r) : ℂ) =
          (Fintype.card (rectRadicalSubgroup F n (r + 1)) : ℂ) * (Fintype.card F : ℂ) ^ r := by
        have hc := Fintype.card_congr (rectRadicalStepEquiv F hrn)
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
        exact_mod_cast hc.symm
      rw [← mul_assoc, hcard_rad, mul_inv_rev, mul_comm ((Fintype.card F : ℂ) ^ r)⁻¹]
      congr 1
      have hprod_sum2 : (∑ v : Fin r → F, ∑ u : rectRadicalSubgroup F n (r + 1),
          φ (glRight u.1 * (etaleEmbed hrn (glRight (mirabolicRadVec v)) *
            (etaleEmbed (le_trans (Nat.le_succ r) hrn) (glDiag γ) * g))) *
            whittakerChar n (-ψ) ⟨u.1, u.2.1⟩ * (-ψ) (superdiagTrace (mirabolicRadVec v).val)) =
          ∑ p : rectRadicalSubgroup F n (r + 1) × (Fin r → F),
            φ (glRight p.1.1 * (etaleEmbed hrn (glRight (mirabolicRadVec p.2)) *
              (etaleEmbed (le_trans (Nat.le_succ r) hrn) (glDiag γ) * g))) *
              whittakerChar n (-ψ) ⟨p.1.1, p.1.2.1⟩ *
              (-ψ) (superdiagTrace (mirabolicRadVec p.2).val) := by
        rw [Fintype.sum_prod_type, sum_comm]
      rw [hprod_sum2, ← Equiv.sum_comp (rectRadicalStepEquiv F hrn).symm]
      refine sum_congr rfl fun u _ ↦ ?_
      set p := (rectRadicalStepEquiv F hrn).symm u
      have hp : p.1.1 * rectEmbed hrn (mirabolicRadVec p.2) = u.1 :=
        congrArg Subtype.val ((rectRadicalStepEquiv F hrn).apply_symm_apply u)
      have hgl : glRight p.1.1 * (etaleEmbed hrn (glRight (mirabolicRadVec p.2)) *
          (etaleEmbed (le_trans (Nat.le_succ r) hrn) (glDiag γ) * g)) =
          glRight u.1 * (etaleEmbed (le_trans (Nat.le_succ r) hrn) (glDiag γ) * g) :=
        Prod.ext (by simp [glRight, etaleEmbed]) (by simp [glRight, etaleEmbed, ← hp, mul_assoc])
      have htr : superdiagTrace u.1.val =
          superdiagTrace p.1.1.val + superdiagTrace (mirabolicRadVec p.2).val := by
        rw [← hp]
        exact superdiagTrace_rectRadical_mul_rectEmbed hrn p.1
          ⟨mirabolicRadVec p.2, (mirabolicRadVec_mem_rectRadicalSubgroup p.2).1⟩
      rw [hgl, mul_assoc]
      exact congrArg (φ _ * ·) (by
        change (-ψ) _ * (-ψ) _ = (-ψ) (superdiagTrace u.1.val)
        rw [htr, AddChar.map_add_eq_mul])
  have hb_ne : bottomBasisVec F r ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f ↦ f ⟨r - 1, Nat.sub_lt hr1 Nat.one_pos⟩) h0
    simp [bottomBasisVec_apply, Nat.sub_add_cancel hr1] at h1
  have hmaps : ∀ γ ∈ (univ : Finset (GL (Fin r) F)),
      Matrix.vecMul (bottomBasisVec F r) γ.val ∈ univ.erase (0 : Fin r → F) :=
    fun γ _ ↦ mem_erase.mpr ⟨vecMul_gl_ne_zero hb_ne γ, mem_univ _⟩
  rw [← hFg0, hFour, mul_sum, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun ξ hξ ↦ ?_
  obtain ⟨γ₀, hγ₀⟩ := exists_gl_bottomRow_eq_of_ne_zero (mem_erase.mp hξ).1
  rw [sum_congr rfl fun γ hγ ↦ (hmode γ).symm.trans (by rw [(mem_filter.mp hγ).2]),
    sum_const, nsmul_eq_mul]
  congr 1
  have hcard_fib : (univ.filter (fun γ : GL (Fin r) F ↦
      Matrix.vecMul (bottomBasisVec F r) γ.val = ξ)).card =
      Fintype.card (mirabolicSubgroup F r) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun γ ↦ ⟨γ.1 * γ₀⁻¹, ?_⟩, fun p ↦ ⟨p.1 * γ₀, ?_⟩,
      fun γ ↦ Subtype.ext (by simp), fun p ↦ Subtype.ext (by simp)⟩
    · change Matrix.vecMul (bottomBasisVec F r) (γ.1.val * (γ₀⁻¹).val) = bottomBasisVec F r
      rw [← Matrix.vecMul_vecMul, (mem_filter.mp γ.2).2, ← hγ₀, Matrix.vecMul_vecMul,
        Units.mul_inv, Matrix.vecMul_one]
    · simp only [mem_filter, mem_univ, true_and, Units.val_mul, ← Matrix.vecMul_vecMul]
      rw [p.2, hγ₀]
  exact_mod_cast hcard_fib.symm
/-- Averaging $W^{(n, m)}_{\varphi, \psi}$ over $N_m(F)$ recovers $W_{\varphi, \psi}$. -/
theorem fullWhittaker_eq_avg_radicalWhittakerProj {F : Type*} [CommRing F] [Finite F]
    {n m : ℕ} (hmn : m ≤ n) (ψ : AddChar F ℂ) (φ : EtaleGL F n → ℂ) (g : EtaleGL F n) :
    HasSum (fun nm : upperUnipotentSubgroup F m ↦
      radicalWhittakerProj n m ψ φ (etaleEmbed hmn (glRight nm.1) * g) * whittakerChar m (-ψ) nm)
      ((Nat.card (upperUnipotentSubgroup F m) : ℂ) * fullWhittaker n ψ φ g) := by
  classical
  cases nonempty_fintype F
  rw [Nat.card_eq_fintype_card]
  suffices hsum : (Fintype.card (upperUnipotentSubgroup F m) : ℂ) * fullWhittaker n ψ φ g =
      ∑ nm : upperUnipotentSubgroup F m,
        radicalWhittakerProj n m ψ φ (etaleEmbed hmn (glRight nm.1) * g) *
          whittakerChar m (-ψ) nm by
    rw [hsum]
    exact hasSum_fintype _
  rw [fullWhittaker_eq_sum]
  simp_rw [radicalWhittakerProj_eq_sum]
  let decomp : rectRadicalSubgroup F n m × upperUnipotentSubgroup F m ≃
      upperUnipotentSubgroup F n := Equiv.ofBijective (fun p ↦ ⟨p.1.1 * rectEmbed hmn p.2.1,
      (upperUnipotentSubgroup F n).mul_mem p.1.2.1 (rectEmbed_mem_upperUnipotentSubgroup hmn p.2)⟩)
      ⟨fun _ _ h ↦ (existsUnique_upperUnipotent_mul_decomp hmn _).unique rfl
        (congrArg Subtype.val h).symm,
       fun u ↦ let ⟨p, hp, _⟩ := existsUnique_upperUnipotent_mul_decomp hmn u
         ⟨p, Subtype.ext hp⟩⟩
  have hcard : (Fintype.card (upperUnipotentSubgroup F n) : ℂ) =
      (Fintype.card (rectRadicalSubgroup F n m) : ℂ) *
        (Fintype.card (upperUnipotentSubgroup F m) : ℂ) := by
    exact_mod_cast (Fintype.card_congr decomp).symm.trans (Fintype.card_prod _ _)
  have hne : (Fintype.card (upperUnipotentSubgroup F m) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsc : (Fintype.card (upperUnipotentSubgroup F m) : ℂ) *
      (Fintype.card (upperUnipotentSubgroup F n) : ℂ)⁻¹ =
      (Fintype.card (rectRadicalSubgroup F n m) : ℂ)⁻¹ := by
    rw [hcard, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hprod_d : (∑ i : rectRadicalSubgroup F n m × upperUnipotentSubgroup F m,
      φ (glRight (decomp i).1 * g) * whittakerChar n (-ψ) (decomp i)) =
      ∑ nm : upperUnipotentSubgroup F m, ∑ u : rectRadicalSubgroup F n m,
        φ (glRight (decomp (u, nm)).1 * g) * whittakerChar n (-ψ) (decomp (u, nm)) := by
    rw [Fintype.sum_prod_type, sum_comm]
  rw [← mul_assoc, hsc, ← Equiv.sum_comp decomp, hprod_d, mul_sum]
  refine sum_congr rfl fun nm _ ↦ ?_
  rw [mul_assoc, sum_mul]
  refine congrArg (_ * ·) (sum_congr rfl fun u _ ↦ ?_)
  have hdec : decomp (u, nm) = ⟨u.1 * rectEmbed hmn nm.1,
      (upperUnipotentSubgroup F n).mul_mem u.2.1
        (rectEmbed_mem_upperUnipotentSubgroup hmn nm)⟩ := rfl
  have hgl : glRight (u.1 * rectEmbed hmn nm.1) * g =
      glRight u.1 * (etaleEmbed hmn (glRight nm.1) * g) :=
    Prod.ext (by simp [glRight, etaleEmbed]) (by simp [glRight, etaleEmbed, mul_assoc])
  rw [hdec, whittakerChar_rectRadical_mul_rectEmbed hmn (-ψ) u nm, hgl]
  ring
private lemma card_mirabolic_succ {F : Type*} [CommRing F] [Fintype F] (r : ℕ) :
    Nat.card (mirabolicSubgroup F (r + 1)) = Fintype.card F ^ r * Nat.card (GL (Fin r) F) := by
  have hmem : ∀ q : (Fin r → F) × GL (Fin r) F,
      mirabolicRadVec q.1 * rectEmbed (Nat.le_succ r) q.2 ∈ mirabolicSubgroup F (r + 1) :=
    fun q ↦ (mirabolicSubgroup F (r + 1)).mul_mem
      (upperUnipotentSubgroup_le_mirabolicSubgroup F (r + 1)
        (mirabolicRadVec_mem_rectRadicalSubgroup q.1).1)
      (rectEmbed_mem_mirabolicSubgroup (Nat.lt_succ_self r) q.2)
  let e : (Fin r → F) × GL (Fin r) F ≃ mirabolicSubgroup F (r + 1) :=
    Equiv.ofBijective (fun q ↦ ⟨mirabolicRadVec q.1 * rectEmbed (Nat.le_succ r) q.2, hmem q⟩)
      ⟨fun q₁ _ h ↦ (mirabolic_eq_radVec_mul_rectEmbed (hmem q₁)).unique rfl
        (congrArg Subtype.val h).symm,
       fun p ↦ let ⟨q, hq, _⟩ := mirabolic_eq_radVec_mul_rectEmbed p.2
         ⟨q, Subtype.ext hq⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin r → F),
    Fintype.card_fun, Fintype.card_fin]
private lemma card_upperUnipotent_succ {F : Type*} [CommRing F] [Fintype F] (r : ℕ) :
    Nat.card (upperUnipotentSubgroup F (r + 1)) =
      Fintype.card F ^ r * Nat.card (upperUnipotentSubgroup F r) := by
  let e : rectRadicalSubgroup F (r + 1) r × upperUnipotentSubgroup F r ≃
      upperUnipotentSubgroup F (r + 1) :=
    Equiv.ofBijective (fun p ↦ ⟨p.1.1 * rectEmbed (Nat.le_succ r) p.2.1,
      (upperUnipotentSubgroup F (r + 1)).mul_mem p.1.2.1
        (rectEmbed_mem_upperUnipotentSubgroup (Nat.le_succ r) p.2)⟩)
      ⟨fun _ _ h ↦ (existsUnique_upperUnipotent_mul_decomp (Nat.le_succ r) _).unique rfl
        (congrArg Subtype.val h).symm,
       fun u ↦ let ⟨p, hp, _⟩ := existsUnique_upperUnipotent_mul_decomp (Nat.le_succ r) u
         ⟨p, Subtype.ext hp⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, ← Nat.card_congr (mirabolicRadVecEquiv F r),
    Nat.card_eq_fintype_card (α := Fin r → F), Fintype.card_fun, Fintype.card_fin]
private lemma sum_etale_mirabolic_step {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r ≤ m) (hmk : m ≤ k) (hrk : r + 1 ≤ k) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    {φ : EtaleGL F k → ℂ} (hφ : IsEtaleAutomorphic φ) (hc : IsHorosphericalCuspidal φ)
    {A : EtaleGL F m → ℂ}
    (hA : ∀ (γ : GL (Fin r) F) (h : EtaleGL F m), A (etaleEmbed hrm (glDiag γ) * h) = A h) :
    (Nat.card (mirabolicSubgroup F r) : ℂ) *
        ∑ h : EtaleGL F m, radicalWhittakerProj k (r + 1) χ φ (etaleEmbed hmk h) * A h =
      (Nat.card (GL (Fin r) F) : ℂ) *
        ∑ h : EtaleGL F m, radicalWhittakerProj k r χ φ (etaleEmbed hmk h) * A h := by
  rw [mul_sum, Nat.card_eq_fintype_card (α := GL (Fin r) F)]
  have hlhs : ∀ h : EtaleGL F m, (Nat.card (mirabolicSubgroup F r) : ℂ) *
        (radicalWhittakerProj k (r + 1) χ φ (etaleEmbed hmk h) * A h) = ∑ γ : GL (Fin r) F,
        radicalWhittakerProj k r χ φ (etaleEmbed hmk (etaleEmbed hrm (glDiag γ) * h)) * A h :=
    fun h ↦ by
      rw [← mul_assoc, ← (hasSum_fintype _).unique
        (radicalWhittakerProj_step_sum hr1 hrk hχ hφ hc (etaleEmbed hmk h)), sum_mul]
      refine sum_congr rfl fun γ _ ↦ ?_
      have hemb : etaleEmbed (le_trans (Nat.le_succ r) hrk) (glDiag γ) * etaleEmbed hmk h =
          etaleEmbed hmk (etaleEmbed hrm (glDiag γ) * h) :=
        Prod.ext (by simp [etaleEmbed, glDiag, rectEmbed_comp hrm hmk])
          (by simp [etaleEmbed, glDiag, rectEmbed_comp hrm hmk])
      rw [hemb]
  simp_rw [hlhs]
  rw [sum_comm]
  have hsh : ∀ γ : GL (Fin r) F, ∑ h : EtaleGL F m,
        radicalWhittakerProj k r χ φ (etaleEmbed hmk (etaleEmbed hrm (glDiag γ) * h)) * A h =
      ∑ h : EtaleGL F m, radicalWhittakerProj k r χ φ (etaleEmbed hmk h) * A h := fun γ ↦ by
    rw [← Equiv.sum_comp (Equiv.mulLeft (etaleEmbed hrm (glDiag γ⁻¹)))]
    refine sum_congr rfl fun h _ ↦ ?_
    change radicalWhittakerProj k r χ φ
        (etaleEmbed hmk (etaleEmbed hrm (glDiag γ) * (etaleEmbed hrm (glDiag γ⁻¹) * h))) *
        A (etaleEmbed hrm (glDiag γ⁻¹) * h) = _
    have hcanc : etaleEmbed hrm (glDiag γ) * (etaleEmbed hrm (glDiag γ⁻¹) * h) = h := by
      rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_mul]
    rw [hcanc, ← hA γ (etaleEmbed hrm (glDiag γ⁻¹) * h), hcanc]
  simp_rw [hsh, sum_const, card_univ, nsmul_eq_mul]
/-- Telescoping mirabolic expansion across $P_n \supset \dots \supset P_{m+1}$ and
$P_m \supset \dots \supset P_1$ for $1 \le m < n$ (Cogdell 2004, Lecture 3). -/
theorem cuspidal_rect_mirabolic_expansion {F : Type*} [Field F] [Finite F] {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {ω : EtaleGL F m → ℂ} (hω_diag : IsEtaleAutomorphic ω)
    {φ₁ : EtaleGL F n → ℂ} (hφ₁ : IsEtaleAutomorphic φ₁) (hc₁ : IsHorosphericalCuspidal φ₁)
    {φ₂ : EtaleGL F m → ℂ} (hφ₂ : IsEtaleAutomorphic φ₂) (hc₂ : IsHorosphericalCuspidal φ₂) :
    HasSum (fun h : EtaleGL F m ↦ radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) *
        fullWhittaker m (-ψ) φ₂ h * ω h)
      ((Nat.card (upperUnipotentSubgroup F m) : ℂ) ^ 2 * rectGlobalPairing hmn ψ ω φ₁ φ₂) := by
  classical
  cases nonempty_fintype F
  have hc_ne : ∀ (α : Type _) [Fintype α] [Nonempty α], (Nat.card α : ℂ) ≠ 0 := fun α _ _ ↦ by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  suffices hmain : (Nat.card (upperUnipotentSubgroup F m) : ℂ) * ∑ h : EtaleGL F m,
        radicalWhittakerProj n (m + 1) ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) * φ₂ h * ω h =
      (Nat.card (GL (Fin m) F) : ℂ) * ∑ h : EtaleGL F m,
        radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) *
          fullWhittaker m (-ψ) φ₂ h * ω h by
    have hG_ne := hc_ne (GL (Fin m) F)
    have hN_ne := hc_ne (upperUnipotentSubgroup F m)
    have hrhs : (Nat.card (upperUnipotentSubgroup F m) : ℂ) ^ 2 * rectGlobalPairing hmn ψ ω φ₁ φ₂ =
        ∑ h : EtaleGL F m, radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) *
            fullWhittaker m (-ψ) φ₂ h * ω h := by
      unfold rectGlobalPairing
      rw [tsum_fintype, Nat.cast_mul, mul_inv_rev]
      refine mul_left_cancel₀ hG_ne (mul_left_cancel₀ hN_ne ?_)
      field_simp [hG_ne, hN_ne]
      linear_combination hmain
    rw [hrhs]
    exact hasSum_fintype _
  let S : ℕ → ℂ := fun r ↦ ∑ h : EtaleGL F m, radicalWhittakerProj m r (-ψ) φ₂ h *
      (radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) * ω h)
  have hstep : ∀ r : ℕ, 1 ≤ r → r < m → (Nat.card (mirabolicSubgroup F r) : ℂ) * S (r + 1) =
        (Nat.card (GL (Fin r) F) : ℂ) * S r := fun r hr1 hrm ↦ by
    simpa only [etaleEmbed_refl] using sum_etale_mirabolic_step hr1 (Nat.le_of_lt hrm) le_rfl
      (Nat.succ_le_of_lt hrm) (neg_addChar_ne_one hψ) hφ₂ hc₂ (fun γ h ↦ by
        have heq : etaleEmbed (Nat.le_of_lt hmn) (etaleEmbed (Nat.le_of_lt hrm) (glDiag γ) * h) =
            etaleEmbed (Nat.le_of_lt hmn) (glDiag (rectEmbed (Nat.le_of_lt hrm) γ)) *
              etaleEmbed (Nat.le_of_lt hmn) h := by simp [etaleEmbed, glDiag]
        rw [heq, radicalWhittakerProj_mirabolic_diag_inv (Nat.le_of_lt hmn) ψ hφ₁
          (rectEmbed_mem_mirabolicSubgroup hrm γ)]
        exact congrArg (_ * ·) (hω_diag (rectEmbed (Nat.le_of_lt hrm) γ) h))
  have htel : ∀ k : ℕ, 1 ≤ k → k ≤ m → (Nat.card (upperUnipotentSubgroup F k) : ℂ) * S k =
        (Nat.card (mirabolicSubgroup F k) : ℂ) * S 1 := by
    intro k hrk hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk
    induction d with
    | zero =>
      have hg0 : Subsingleton (GL (Fin 0) F) :=
        ⟨fun a b ↦ Units.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)⟩
      have hu0 : Subsingleton (upperUnipotentSubgroup F 0) :=
        ⟨fun a b ↦ Subtype.ext (hg0.elim a.1 b.1)⟩
      rw [show (1 + 0 : ℕ) = 0 + 1 from rfl, card_upperUnipotent_succ 0, card_mirabolic_succ 0,
        pow_zero, one_mul, one_mul, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_eq_one_iff.mpr ⟨1, fun x ↦ hu0.elim x 1⟩,
        Fintype.card_eq_one_iff.mpr ⟨1, fun x ↦ hg0.elim x 1⟩]
    | succ d ih =>
      have hlt : 1 + d < m := by omega
      have hcP : (Nat.card (mirabolicSubgroup F (1 + d + 1)) : ℂ) =
          (Fintype.card F : ℂ) ^ (1 + d) * (Nat.card (GL (Fin (1 + d)) F) : ℂ) := by
        exact_mod_cast card_mirabolic_succ (1 + d)
      have hcN : (Nat.card (upperUnipotentSubgroup F (1 + d + 1)) : ℂ) =
          (Fintype.card F : ℂ) ^ (1 + d) * (Nat.card (upperUnipotentSubgroup F (1 + d)) : ℂ) := by
        exact_mod_cast card_upperUnipotent_succ (1 + d)
      refine mul_left_cancel₀ (hc_ne (mirabolicSubgroup F (1 + d))) ?_
      linear_combination
        (Fintype.card F : ℂ) ^ (1 + d) * (Nat.card (upperUnipotentSubgroup F (1 + d)) : ℂ) *
          hstep (1 + d) (Nat.le_add_right 1 d) hlt +
        (Fintype.card F : ℂ) ^ (1 + d) * (Nat.card (GL (Fin (1 + d)) F) : ℂ) *
          ih (Nat.le_add_right 1 d) (Nat.le_of_lt hlt) +
        (Nat.card (mirabolicSubgroup F (1 + d)) : ℂ) * S (1 + d + 1) * hcN -
        (Nat.card (mirabolicSubgroup F (1 + d)) : ℂ) * S 1 * hcP
  have houter : (Nat.card (mirabolicSubgroup F m) : ℂ) * ∑ h : EtaleGL F m,
        radicalWhittakerProj n (m + 1) ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) * φ₂ h * ω h =
      (Nat.card (GL (Fin m) F) : ℂ) * S m := by
    have h1 := sum_etale_mirabolic_step hm1 le_rfl (Nat.le_of_lt hmn) (Nat.succ_le_of_lt hmn)
      hψ hφ₁ hc₁ (A := fun h ↦ φ₂ h * ω h) (fun γ h ↦ by
        rw [etaleEmbed_refl, hφ₂ γ h, hω_diag γ h])
    have hSm : ∑ h : EtaleGL F m,
        radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) * (φ₂ h * ω h) = S m :=
      sum_congr rfl fun h _ ↦ by
        rw [← radicalWhittakerProj_self m (-ψ) φ₂ h]
        ring
    simpa only [mul_assoc, hSm] using h1
  have hS1 : S 1 = ∑ h : EtaleGL F m,
      radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) *
        fullWhittaker m (-ψ) φ₂ h * ω h := sum_congr rfl fun h _ ↦ by
    have heq_sub := rectRadicalSubgroup_eq_upperUnipotent_of_le_one F m le_rfl
    let es := Equiv.subtypeEquivRight fun g ↦ Subgroup.ext_iff.mp heq_sub g
    have hw1 : radicalWhittakerProj m 1 (-ψ) φ₂ h = fullWhittaker m (-ψ) φ₂ h := by
      rw [radicalWhittakerProj_eq_sum, fullWhittaker_eq_sum, Fintype.card_congr es,
        Fintype.sum_equiv es (fun u ↦ φ₂ (glRight u.1 * h) * whittakerChar m (- -ψ) ⟨u.1, u.2.1⟩)
          (fun u ↦ φ₂ (glRight u.1 * h) * whittakerChar m (- -ψ) u) (fun _ ↦ rfl)]
    change radicalWhittakerProj m 1 (-ψ) φ₂ h * _ = _
    rw [hw1]
    ring
  refine mul_left_cancel₀ (hc_ne (mirabolicSubgroup F m)) ?_
  linear_combination (Nat.card (upperUnipotentSubgroup F m) : ℂ) * houter +
    (Nat.card (GL (Fin m) F) : ℂ) * htel m hm1 le_rfl +
    (Nat.card (GL (Fin m) F) : ℂ) * (Nat.card (mirabolicSubgroup F m) : ℂ) * hS1
/-- Rectangular Rankin–Selberg projection unfolding for all $n > m \ge 1$
(Jacquet–Piatetski-Shapiro–Shalika, Cogdell 2004, Lecture 3). -/
theorem rectangular_rankin_selberg_unfolding {F : Type*} [Field F] [Finite F] {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {ω : EtaleGL F m → ℂ} (hω_diag : IsEtaleAutomorphic ω)
    (hω_unip : ∀ (u : upperUnipotentSubgroup F m) (g : EtaleGL F m), ω (glRight u.1 * g) = ω g)
    {φ₁ : EtaleGL F n → ℂ} (hφ₁ : IsEtaleAutomorphic φ₁) (hc₁ : IsHorosphericalCuspidal φ₁)
    {φ₂ : EtaleGL F m → ℂ} (hφ₂ : IsEtaleAutomorphic φ₂) (hc₂ : IsHorosphericalCuspidal φ₂) :
    rectGlobalPairing hmn ψ ω φ₁ φ₂ = rectWhittakerPairing (Nat.le_of_lt hmn) ω
        (fullWhittaker n ψ φ₁) (fullWhittaker m (-ψ) φ₂) := by
  classical
  cases nonempty_fintype F
  have hexp := (hasSum_fintype _).unique
    (cuspidal_rect_mirabolic_expansion hm1 hmn hψ hω_diag hφ₁ hc₁ hφ₂ hc₂)
  have hW2 : ∀ (nm : upperUnipotentSubgroup F m) (g : EtaleGL F m),
      fullWhittaker m (-ψ) φ₂ (glRight nm.1 * g) =
        whittakerChar m (-ψ) nm * fullWhittaker m (-ψ) φ₂ g := fun nm g ↦ by
    rw [fullWhittaker_eq_sum, fullWhittaker_eq_sum, neg_neg, mul_left_comm]
    congr 1
    rw [mul_sum, ← Equiv.sum_comp (Equiv.mulRight nm⁻¹)]
    refine sum_congr rfl fun u _ ↦ ?_
    change φ₂ (glRight (u * nm⁻¹).1 * (glRight nm.1 * g)) * whittakerChar m ψ (u * nm⁻¹) =
      whittakerChar m (-ψ) nm * (φ₂ (glRight u.1 * g) * whittakerChar m ψ u)
    have hgl : glRight (u * nm⁻¹).1 * (glRight nm.1 * g) = glRight u.1 * g := by
      rw [← mul_assoc, ← map_mul, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right]
    have hinv_tr : whittakerChar m ψ nm⁻¹ = whittakerChar m (-ψ) nm := by
      have h0 : superdiagTrace (nm⁻¹).1.val + superdiagTrace nm.1.val = 0 := by
        rw [← superdiagTrace_mul_of_isUpperUnipotent nm⁻¹.2 nm.2, Subgroup.coe_inv,
          Units.inv_mul, superdiagTrace_one]
      change ψ (superdiagTrace (nm⁻¹).1.val) = ψ (-superdiagTrace nm.1.val)
      rw [eq_neg_of_add_eq_zero_left h0]
    rw [hgl, map_mul, hinv_tr]
    ring
  have hN_ne : (Nat.card (upperUnipotentSubgroup F m) : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS1 : (Nat.card (upperUnipotentSubgroup F m) : ℂ) * ∑ g : EtaleGL F m,
        fullWhittaker n ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) g) * fullWhittaker m (-ψ) φ₂ g * ω g =
      (Nat.card (upperUnipotentSubgroup F m) : ℂ) * ∑ h : EtaleGL F m,
        radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) *
          fullWhittaker m (-ψ) φ₂ h * ω h := by
    rw [mul_sum]
    have hlhs : ∀ g : EtaleGL F m, (Nat.card (upperUnipotentSubgroup F m) : ℂ) *
          (fullWhittaker n ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) g) *
            fullWhittaker m (-ψ) φ₂ g * ω g) = ∑ nm : upperUnipotentSubgroup F m,
          radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) (glRight nm.1 * g)) *
            fullWhittaker m (-ψ) φ₂ (glRight nm.1 * g) * ω (glRight nm.1 * g) := fun g ↦ by
      rw [← mul_assoc, ← mul_assoc, ← (hasSum_fintype _).unique
        (fullWhittaker_eq_avg_radicalWhittakerProj (Nat.le_of_lt hmn) ψ φ₁
          (etaleEmbed (Nat.le_of_lt hmn) g)), sum_mul, sum_mul]
      refine sum_congr rfl fun nm _ ↦ ?_
      have hw_inv : whittakerChar m (-ψ) nm * whittakerChar m ψ nm = 1 := by
        change (-ψ) (superdiagTrace nm.1.val) * ψ (superdiagTrace nm.1.val) = 1
        have hn_eq : (-ψ) (superdiagTrace nm.1.val) = ψ (-superdiagTrace nm.1.val) := rfl
        rw [hn_eq, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      have hW2_inv : fullWhittaker m (-ψ) φ₂ g =
          whittakerChar m ψ nm * fullWhittaker m (-ψ) φ₂ (glRight nm.1 * g) := by
        rw [hW2 nm g, ← mul_assoc, mul_comm (whittakerChar m ψ nm), hw_inv, one_mul]
      rw [map_mul, hW2_inv, hω_unip nm g]
      linear_combination (radicalWhittakerProj n m ψ φ₁
        (etaleEmbed (Nat.le_of_lt hmn) (glRight nm.1) * etaleEmbed (Nat.le_of_lt hmn) g) *
        fullWhittaker m (-ψ) φ₂ (glRight nm.1 * g) * ω g) * hw_inv
    simp_rw [hlhs]
    rw [sum_comm]
    have hsh : ∀ nm : upperUnipotentSubgroup F m, ∑ g : EtaleGL F m,
          radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) (glRight nm.1 * g)) *
            fullWhittaker m (-ψ) φ₂ (glRight nm.1 * g) * ω (glRight nm.1 * g) = ∑ h : EtaleGL F m,
          radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) *
            fullWhittaker m (-ψ) φ₂ h * ω h := fun nm ↦
      Fintype.sum_equiv (Equiv.mulLeft (glRight nm.1))
        (fun g ↦ radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) (glRight nm.1 * g)) *
          fullWhittaker m (-ψ) φ₂ (glRight nm.1 * g) * ω (glRight nm.1 * g))
        (fun h ↦ radicalWhittakerProj n m ψ φ₁ (etaleEmbed (Nat.le_of_lt hmn) h) *
          fullWhittaker m (-ψ) φ₂ h * ω h) (fun _ ↦ rfl)
    simp_rw [hsh, sum_const, card_univ, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card]
  unfold rectWhittakerPairing
  rw [tsum_fintype, mul_left_cancel₀ hN_ne hS1, hexp, Nat.cast_pow,
    inv_mul_cancel_left₀ (pow_ne_zero 2 hN_ne)]
private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases eq_or_ne x.val 0 with h0 | h1
  · exact Or.inl ((ZMod.val_eq_zero x).mp h0)
  · have hlt := ZMod.val_lt x
    have hv1 : x.val = 1 := by omega
    exact Or.inr (by rw [← ZMod.natCast_zmod_val x, hv1, Nat.cast_one])
/-- Nontrivial additive character on $\mathbb{F}_2$, rank-$2$ cusp form via
$\mathrm{GL}_2(\mathbb{F}_2) \cong S_3$, and non-cuspidal unfolding failure for all $n \ge 2$. -/
def charF2 : AddChar (ZMod 2) ℂ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := rfl
  map_add_eq_mul' a b := by
    have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · rcases zmod2_eq_zero_or_one b with rfl | rfl
      · norm_num
      · simp [h10]
    · rcases zmod2_eq_zero_or_one b with rfl | rfl
      · simp [h10]
      · simp [h10, h11]
private lemma charF2_one : charF2 1 = -1 := by
  change (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1
  simp [one_ne_zero]
/-- Action homomorphism $\mathrm{GL}_2(\mathbb{F}_2) \to \mathrm{Sym}(\mathbb{F}_2^2 \setminus
  \{0\})$. -/
def permGL2F2 : GL (Fin 2) (ZMod 2) →* Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0} where
  toFun g := ⟨fun v ↦ ⟨Matrix.mulVec g.val v.1, fun hz ↦ v.2 (by
        rw [← Matrix.one_mulVec v.1, ← Units.inv_mul g, ← Matrix.mulVec_mulVec, hz,
          Matrix.mulVec_zero])⟩, fun v ↦ ⟨Matrix.mulVec (g⁻¹).val v.1, fun hz ↦ v.2 (by
        rw [← Matrix.one_mulVec v.1, ← Units.mul_inv g, ← Matrix.mulVec_mulVec, hz,
          Matrix.mulVec_zero])⟩, fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec]),
     fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])⟩
  map_one' := Equiv.ext fun v ↦ Subtype.ext (Matrix.one_mulVec v.1)
  map_mul' a b := Equiv.ext fun v ↦ Subtype.ext (Matrix.mulVec_mulVec v.1 a.val b.val).symm
/-- Alternating-sign rank-$2$ cusp form on `EtaleGL (ZMod 2) 2`. -/
def cuspFormGL2F2 (g : EtaleGL (ZMod 2) 2) : ℂ :=
  ((Equiv.Perm.sign (permGL2F2 (g.1⁻¹ * g.2)) : ℤ) : ℂ)
private lemma cuspFormGL2F2_glRight (u : GL (Fin 2) (ZMod 2)) (g : EtaleGL (ZMod 2) 2) :
    cuspFormGL2F2 (glRight u * g) =
      ((Equiv.Perm.sign (permGL2F2 u) : ℤ) : ℂ) * cuspFormGL2F2 g := by
  change ((Equiv.Perm.sign (permGL2F2 ((1 * g.1)⁻¹ * (u * g.2))) : ℤ) : ℂ) =
    ((Equiv.Perm.sign (permGL2F2 u) : ℤ) : ℂ) * cuspFormGL2F2 g
  unfold cuspFormGL2F2
  simp only [one_mul, map_mul, map_inv]
  have hcomm : (Equiv.Perm.sign (permGL2F2 g.1))⁻¹ *
      (Equiv.Perm.sign (permGL2F2 u) * Equiv.Perm.sign (permGL2F2 g.2)) =
      Equiv.Perm.sign (permGL2F2 u) *
        ((Equiv.Perm.sign (permGL2F2 g.1))⁻¹ * Equiv.Perm.sign (permGL2F2 g.2)) :=
    mul_left_comm _ _ _
  rw [hcomm, Units.val_mul, Int.cast_mul]
private lemma sum_zmod2 (f : ZMod 2 → ℂ) : ∑ x : ZMod 2, f x = f 0 + f 1 := Fin.sum_univ_two f
theorem isHorosphericalCuspidal_gl2_f2_sign :
    IsEtaleAutomorphic cuspFormGL2F2 ∧ IsHorosphericalCuspidal cuspFormGL2F2 ∧
      fullWhittaker 2 charF2 cuspFormGL2F2 1 = 1 := by
  classical
  have hsub_eq : horosphericalSubgroup (ZMod 2) 2 1 = rectRadicalSubgroup (ZMod 2) 2 1 :=
    le_antisymm (horosphericalSubgroup_le_rectRadicalSubgroup _ _ _) fun g hg i j hij ↦ by
      by_cases hi : i.val < 1
      · exact hg.2 i j hi (by omega)
      · obtain rfl : i = 1 := Fin.ext (by omega)
        fin_cases j
        · exact hg.1.2 1 0 Fin.zero_lt_one
        · simpa using hg.1.1 1
  let ec : ZMod 2 ≃ rectRadicalSubgroup (ZMod 2) 2 1 :=
    (Equiv.funUnique (Fin 1) (ZMod 2)).symm.trans (mirabolicRadVecEquiv (ZMod 2) 1)
  have hsign1 : Equiv.Perm.sign (permGL2F2 (mirabolicRadVec (fun _ : Fin 1 ↦ (1 : ZMod 2)))) =
      -1 := by decide
  have hec0 : (ec 0).1 = 1 := by
    change mirabolicRadVec ((Equiv.funUnique (Fin 1) (ZMod 2)).symm 0) = 1
    rw [show (Equiv.funUnique (Fin 1) (ZMod 2)).symm 0 = 0 from funext fun _ ↦ rfl,
      mirabolicRadVec_zero]
  have hec1 : (ec 1).1 = mirabolicRadVec (fun _ ↦ 1) := rfl
  refine ⟨isEtaleAutomorphic_relQuot (fun x ↦ ((Equiv.Perm.sign (permGL2F2 x) : ℤ) : ℂ)),
    fun r hr1 hr2 g ↦ ?_, ?_⟩
  · obtain rfl : r = 1 := by omega
    rw [tsum_fintype]
    let eh := Equiv.subtypeEquivRight fun x ↦ Subgroup.ext_iff.mp hsub_eq x
    rw [Fintype.sum_equiv eh (fun b ↦ cuspFormGL2F2 (glRight b.1 * g))
      (fun u ↦ cuspFormGL2F2 (glRight u.1 * g)) (fun _ ↦ rfl), ← Equiv.sum_comp ec, sum_zmod2]
    rw [hec0, hec1, cuspFormGL2F2_glRight, cuspFormGL2F2_glRight, map_one, map_one, hsign1]
    norm_num
  · have hunip := rectRadicalSubgroup_eq_upperUnipotent_of_le_one (ZMod 2) 2 le_rfl
    let eu := ec.trans (Equiv.subtypeEquivRight fun x ↦ Subgroup.ext_iff.mp hunip x)
    rw [fullWhittaker_eq_sum, ← Fintype.card_congr eu, ZMod.card 2, ← Equiv.sum_comp eu, sum_zmod2]
    have htr1 : superdiagTrace (mirabolicRadVec (fun _ : Fin 1 ↦ (1 : ZMod 2))).val = 1 := by
      rw [superdiagTrace_mirabolicRadVec, dotProduct, Fin.sum_univ_one]
      simp [bottomBasisVec_apply]
    have hwh1 : whittakerChar 2 (-charF2) ⟨mirabolicRadVec (fun _ : Fin 1 ↦ (1 : ZMod 2)),
        (mirabolicRadVec_mem_rectRadicalSubgroup _).1⟩ = -1 := by
      change (-charF2) (superdiagTrace (mirabolicRadVec (fun _ : Fin 1 ↦ (1 : ZMod 2))).val) = -1
      rw [htr1]
      have hn1 : (-charF2) (1 : ZMod 2) = charF2 (-1) := rfl
      have hm1 : (-1 : ZMod 2) = 1 := rfl
      rw [hn1, hm1, charF2_one]
    have heu0 : eu 0 = 1 := Subtype.ext hec0
    have heu1 : eu 1 = ⟨mirabolicRadVec (fun _ ↦ 1),
        (mirabolicRadVec_mem_rectRadicalSubgroup _).1⟩ := rfl
    rw [heu0, heu1, Subgroup.coe_one, cuspFormGL2F2_glRight, cuspFormGL2F2_glRight, map_one,
      map_one, hsign1, hwh1, map_one, show cuspFormGL2F2 1 = 1 by simp [cuspFormGL2F2]]
    norm_num
theorem exists_noncuspidal_rectangular_unfolding_failure {n : ℕ} (hn : 2 ≤ n) :
    ∃ φ₁ : EtaleGL (ZMod 2) n → ℂ, IsEtaleAutomorphic φ₁ ∧ ¬ IsHorosphericalCuspidal φ₁ ∧
        rectGlobalPairing (Nat.lt_of_lt_of_le Nat.one_lt_two hn) charF2 (fun _ ↦ 1)
          φ₁ (fun _ ↦ 1) ≠ rectWhittakerPairing (le_trans (Nat.le_succ 1) hn) (fun _ ↦ 1)
            (fullWhittaker n charF2 φ₁) (fullWhittaker 1 (-charF2) (fun _ ↦ 1)) := by
  classical
  let φ₁ : EtaleGL (ZMod 2) n → ℂ := fun g ↦ if g.1⁻¹ * g.2 = 1 then 1 else 0
  have hgl1 : ∀ a : GL (Fin 1) (ZMod 2), a = 1 := fun a ↦ Units.ext (Matrix.ext fun i j ↦ by
    fin_cases i
    fin_cases j
    have ha : a.val 0 0 ≠ 0 := fun hz ↦ zero_ne_one (α := ZMod 2) (by
      simpa [Matrix.mul_apply, hz] using congrArg (fun M ↦ M 0 0) (Units.mul_inv a))
    exact (zmod2_eq_zero_or_one (a.val 0 0)).resolve_left ha)
  have het1 : ∀ g : EtaleGL (ZMod 2) 1, g = 1 := fun g ↦ Prod.ext (hgl1 g.1) (hgl1 g.2)
  have het1_univ : (univ : Finset (EtaleGL (ZMod 2) 1)) = {1} := by
    ext g
    simp [het1 g]
  have hcN1 : Nat.card (upperUnipotentSubgroup (ZMod 2) 1) = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨1, fun a ↦ Subtype.ext (hgl1 a.1)⟩
  have hcG1 : Nat.card (GL (Fin 1) (ZMod 2)) = 1 := Nat.card_eq_one_iff_exists.mpr ⟨1, hgl1⟩
  have hφ₁_right : ∀ u : GL (Fin n) (ZMod 2), φ₁ (glRight u) = if u = 1 then 1 else 0 :=
    fun u ↦ by simp [φ₁, glRight]
  have hn_not_cusp : ¬ IsHorosphericalCuspidal φ₁ := fun hc ↦ by
    have h1 := hc 1 le_rfl (Nat.lt_of_lt_of_le Nat.one_lt_two hn) 1
    rw [tsum_fintype, sum_eq_single 1] at h1
    · simp [φ₁] at h1
    · exact fun v _ hv1 ↦ by simp [mul_one, hφ₁_right, hv1]
    · exact fun hm ↦ absurd (mem_univ 1) hm
  refine ⟨φ₁, isEtaleAutomorphic_relQuot (fun x ↦ if x = 1 then 1 else 0), hn_not_cusp, ?_⟩
  have hrad_val : radicalWhittakerProj n 2 charF2 φ₁ 1 =
      (Fintype.card (rectRadicalSubgroup (ZMod 2) n 2) : ℂ)⁻¹ := by
    rw [radicalWhittakerProj_eq_sum, sum_eq_single 1]
    · have hφ1 : φ₁ (glRight (1 : rectRadicalSubgroup (ZMod 2) n 2).1 * 1) = 1 := by simp [φ₁]
      have hsub1 : (⟨(1 : rectRadicalSubgroup (ZMod 2) n 2).1,
          (1 : rectRadicalSubgroup (ZMod 2) n 2).2.1⟩ :
          upperUnipotentSubgroup (ZMod 2) n) = 1 := rfl
      rw [hφ1, hsub1, map_one, one_mul, mul_one]
    · exact fun u _ hu1 ↦ by simp [mul_one, hφ₁_right, hu1]
    · exact fun hm ↦ absurd (mem_univ 1) hm
  have hfw1_val : fullWhittaker n charF2 φ₁ 1 =
      (Fintype.card (upperUnipotentSubgroup (ZMod 2) n) : ℂ)⁻¹ := by
    rw [fullWhittaker_eq_sum, sum_eq_single 1]
    · simp [φ₁]
    · exact fun u _ hu1 ↦ by simp [mul_one, hφ₁_right, hu1]
    · exact fun hm ↦ absurd (mem_univ 1) hm
  have hfw2_val : fullWhittaker 1 (-charF2) (fun _ ↦ 1) 1 = 1 := by
    rw [fullWhittaker, hcN1, tsum_fintype]
    have ha1 : ∀ a : upperUnipotentSubgroup (ZMod 2) 1, a = 1 := fun a ↦ Subtype.ext (hgl1 a.1)
    have hu1 : (univ : Finset (upperUnipotentSubgroup (ZMod 2) 1)) = {1} := by
      ext a
      simp [ha1 a]
    rw [hu1, sum_singleton]
    simp
  have hglob : rectGlobalPairing (Nat.lt_of_lt_of_le Nat.one_lt_two hn) charF2 (fun _ ↦ 1)
      φ₁ (fun _ ↦ 1) = (Fintype.card (rectRadicalSubgroup (ZMod 2) n 2) : ℂ)⁻¹ := by
    rw [rectGlobalPairing, hcN1, hcG1, tsum_fintype, het1_univ, sum_singleton, map_one, hrad_val]
    norm_num
  have hwhitt : rectWhittakerPairing (le_trans (Nat.le_succ 1) hn) (fun _ ↦ 1)
      (fullWhittaker n charF2 φ₁) (fullWhittaker 1 (-charF2) (fun _ ↦ 1)) =
      (Fintype.card (upperUnipotentSubgroup (ZMod 2) n) : ℂ)⁻¹ := by
    rw [rectWhittakerPairing, hcN1, tsum_fintype, het1_univ, sum_singleton, map_one, hfw1_val,
      hfw2_val]
    norm_num
  rw [hglob, hwhitt]
  have heq_sub := rectRadicalSubgroup_eq_upperUnipotent_of_le_one (ZMod 2) n le_rfl
  let es := (rectRadicalStepEquiv (ZMod 2) hn).trans
    (Equiv.subtypeEquivRight fun x ↦ Subgroup.ext_iff.mp heq_sub x)
  have hcard2 : Fintype.card (upperUnipotentSubgroup (ZMod 2) n) =
      Fintype.card (rectRadicalSubgroup (ZMod 2) n 2) * 2 := by
    rw [← Fintype.card_congr es, Fintype.card_prod, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin, pow_one]
  have hc_pos : 0 < Fintype.card (rectRadicalSubgroup (ZMod 2) n 2) := Fintype.card_pos
  intro h_eq
  have hnat_eq : Fintype.card (rectRadicalSubgroup (ZMod 2) n 2) =
      Fintype.card (upperUnipotentSubgroup (ZMod 2) n) := Nat.cast_injective (inv_injective h_eq)
  omega
/-! ### 4. Unramified Casselman–Shalika Values and All-Rank Cauchy Zeta Identity -/
/-- Dominant coweights $\lambda_0 \le \dots \le \lambda_{m-1}$ in $\mathbb{N}^m$, degree,
complete homogeneous polynomials $h_d(\alpha)$, and Jacobi–Trudi Schur polynomials. -/
abbrev DomCoweight (m : ℕ) : Type := Fin m →o ℕ
/-- Total degree $|\lambda| = \sum_r \lambda_r$ of a dominant coweight $\lambda$. -/
def coweightDeg {m : ℕ} (lam : DomCoweight m) : ℕ := ∑ r : Fin m, lam r
/-- Complete homogeneous symmetric polynomial $h_d(\alpha)$ for $d \in \mathbb{N}$. -/
def completeHomogNat : {n : ℕ} → (Fin n → ℂ) → ℕ → ℂ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, α, d =>
      ∑ k ∈ range (d + 1), completeHomogNat (α ∘ Fin.castSucc) k * (α (Fin.last _)) ^ (d - k)
/-- Integer-indexed extension of $h_k(\alpha)$ vanishing for $k < 0$. -/
def completeHomog {n : ℕ} (α : Fin n → ℂ) (k : ℤ) : ℂ :=
  if k < 0 then 0 else completeHomogNat α k.natAbs
/-- Rectangular $m \times m$ Jacobi--Trudi Schur polynomial $s_\lambda^{(n,m)}(\alpha)$. -/
def schurPoly (n m : ℕ) (α : Fin n → ℂ) (lam : DomCoweight m) : ℂ :=
  (Matrix.of fun r c : Fin m ↦ completeHomog α ((lam r : ℤ) + (r.val : ℤ) - (c.val : ℤ))).det
/-- Borel half-modulus exponent $\rho_m(\lambda) = \frac{1}{2}\sum_r (2r + 1 - m)\lambda_r$. -/
noncomputable def borelHalfModulusExp {m : ℕ} (lam : DomCoweight m) : ℝ :=
  (∑ r : Fin m, (2 * (r.val : ℝ) + 1 - (m : ℝ)) * (lam r : ℝ)) / 2
/-- Zero-padded extension $\lambda^{[n]} \in \mathrm{DomCoweight}(n)$ of $\lambda$ for $m \le n$. -/
def coweightRectExtend {n m : ℕ} (hmn : m ≤ n) (lam : DomCoweight m) : DomCoweight n where
  toFun i := if h : n - m ≤ i.val then lam ⟨i.val - (n - m), by omega⟩ else 0
  monotone' i j hij := by
    by_cases hi : n - m ≤ i.val
    · simp only [hi, le_trans hi hij, ↓reduceDIte]
      exact lam.monotone (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hij (n - m)))
    · simp [hi]
/-- Casselman–Shalika Whittaker value, Iwasawa weight, multi-index local Rankin–Selberg zeta
series, and local Euler factor for all $n \ge m \ge 1$. -/
noncomputable def casselmanShalikaVal {m : ℕ} (q : ℝ) (β : Fin m → ℂ) (lam : DomCoweight m) : ℂ :=
  ((q : ℂ) ^ ((-borelHalfModulusExp lam : ℝ) : ℂ)) * schurPoly m m β lam
/-- Iwasawa torus measure weight $q^{2\rho_m(\lambda)}$ at dominant coweight $\lambda$. -/
noncomputable def iwasawaTorusWeight {m : ℕ} (q : ℝ) (lam : DomCoweight m) : ℂ :=
  (q : ℂ) ^ ((2 * borelHalfModulusExp lam : ℝ) : ℂ)
/-- Dominant-coweight Casselman--Shalika local Rankin--Selberg summand for $m \le n$. -/
noncomputable def casselmanShalikaZetaTerm {n m : ℕ} (hmn : m ≤ n) (q : ℝ)
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) (lam : DomCoweight m) : ℂ :=
  casselmanShalikaVal q α (coweightRectExtend hmn lam) *
    casselmanShalikaVal q β lam * iwasawaTorusWeight q lam *
    (q : ℂ) ^ (-(s - (((n : ℝ) - (m : ℝ)) / 2 : ℂ)) * (coweightDeg lam : ℂ))
/-- Multi-index Cauchy local Rankin--Selberg summand $\prod_j h_{\kappa_j}(\alpha)(\beta_j
  q^{-s})^{\kappa_j}$. -/
noncomputable def unramifiedLocalZetaTerm {n m : ℕ} (q : ℝ)
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) (κ : Fin m → ℕ) : ℂ :=
  ∏ j : Fin m, completeHomogNat α (κ j) * (β j * (q : ℂ) ^ (-s)) ^ (κ j)
/-- Unramified local Rankin--Selberg zeta series $\Psi_v(s, \alpha, \beta; q)$. -/
noncomputable def unramifiedLocalZeta {n m : ℕ} (q : ℝ)
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) : ℂ :=
  ∑' κ : Fin m → ℕ, unramifiedLocalZetaTerm q α β s κ
/-- Degree-$nm$ unramified local Rankin--Selberg Euler factor $\prod_{i,j} (1 - \alpha_i
  \beta_j q^{-s})^{-1}$. -/
noncomputable def localRankinEulerFactor (n m : ℕ) (q : ℝ)
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * (q : ℂ) ^ (-s))⁻¹
/-- Generating product $\prod_i (1 - \alpha_i z)^{-1}$ of complete homogeneous polynomials. -/
noncomputable def completeHomogGenProd {n : ℕ} (α : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∏ i : Fin n, (1 - α i * z)⁻¹
@[scoped simp] lemma completeHomogNat_zero {n : ℕ} (α : Fin n → ℂ) : completeHomogNat α 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [completeHomogNat, ih (α ∘ Fin.castSucc)]
private lemma completeHomogNat_smul : ∀ {n : ℕ} (c : ℂ) (α : Fin n → ℂ) (d : ℕ),
      completeHomogNat (fun i ↦ c * α i) d = c ^ d * completeHomogNat α d
  | 0, _, _, 0 => by simp [completeHomogNat]
  | 0, _, _, _ + 1 => by simp [completeHomogNat]
  | _ + 1, c, α, d => by
      simp only [completeHomogNat, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkd : k + (d - k) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
      have hih := completeHomogNat_smul c (α ∘ Fin.castSucc) k
      dsimp only [Function.comp_def] at hih ⊢
      rw [hih, mul_pow]
      calc (c ^ k * completeHomogNat (fun x ↦ α x.castSucc) k) * (c ^ (d - k) * α (Fin.last _) ^ _)
          = (c ^ k * c ^ (d - k)) *
              (completeHomogNat (fun x ↦ α x.castSucc) k * α (Fin.last _) ^ (d - k)) := by ring
        _ = c ^ d * (completeHomogNat (fun x ↦ α x.castSucc) k * α (Fin.last _) ^ (d - k)) := by
            rw [← pow_add, hkd]
/-- Absolute convergence of $\sum_{d=0}^\infty h_d(\alpha) z^d$ on the open unit polydisc. -/
theorem summable_completeHomogNat_mul_pow {n : ℕ} (α : Fin n → ℂ) (z : ℂ)
    (hz : ∀ i : Fin n, ‖α i * z‖ < 1) : Summable (fun d : ℕ ↦ ‖completeHomogNat α d * z ^ d‖) := by
  induction n with
  | zero =>
    refine summable_of_ne_finset_zero (s := {0}) fun d hd ↦ ?_
    rcases d with _ | d
    · exact absurd (mem_singleton_self 0) hd
    · simp [completeHomogNat]
  | succ n ih =>
    have hf := ih (α ∘ Fin.castSucc) (fun i ↦ hz i.castSucc)
    have hg : Summable (fun r : ℕ ↦ ‖(α (Fin.last n) * z) ^ r‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hz (Fin.last n))
    refine (summable_norm_sum_mul_range_of_summable_norm hf hg).congr fun d ↦ ?_
    congr 1
    simp only [completeHomogNat, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkd : k + (d - k) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
    calc completeHomogNat (α ∘ Fin.castSucc) k * z ^ k * (α (Fin.last n) * z) ^ (d - k)
        = completeHomogNat (α ∘ Fin.castSucc) k * α (Fin.last n) ^ (d - k) *
            (z ^ k * z ^ (d - k)) := by
          rw [mul_pow]
          ring
      _ = completeHomogNat (α ∘ Fin.castSucc) k * α (Fin.last n) ^ (d - k) * z ^ d := by
          rw [← pow_add, hkd]
/-- Euler product evaluation $\sum_{d=0}^\infty h_d(\alpha) z^d = \prod_i (1 - \alpha_i z)^{-1}$. -/
theorem tsum_completeHomogNat_mul_pow {n : ℕ} (α : Fin n → ℂ) (z : ℂ)
    (hz : ∀ i : Fin n, ‖α i * z‖ < 1) :
    HasSum (fun d : ℕ ↦ completeHomogNat α d * z ^ d) (completeHomogGenProd α z) := by
  induction n with
  | zero =>
    unfold completeHomogGenProd
    rw [Fintype.prod_empty, show (1 : ℂ) = completeHomogNat α 0 * z ^ 0 by simp]
    refine hasSum_single 0 fun d hd ↦ ?_
    rcases d with _ | d
    · exact absurd rfl hd
    · simp [completeHomogNat]
  | succ n ih =>
    have hf_norm := summable_completeHomogNat_mul_pow (α ∘ Fin.castSucc) z (fun i ↦ hz i.castSucc)
    have hf_sum := ih (α ∘ Fin.castSucc) (fun i ↦ hz i.castSucc)
    have hg_norm : Summable (fun r : ℕ ↦ ‖(α (Fin.last n) * z) ^ r‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hz (Fin.last n))
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    have hprod : completeHomogGenProd (α ∘ Fin.castSucc) z * (1 - α (Fin.last n) * z)⁻¹ =
        completeHomogGenProd α z := by
      unfold completeHomogGenProd
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hf_sum.tsum_eq, (hasSum_geometric_of_norm_lt_one (hz (Fin.last n))).tsum_eq, hprod]
      at hcauchy
    refine hcauchy.congr_fun fun d ↦ ?_
    simp only [completeHomogNat, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkd : k + (d - k) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
    symm
    calc completeHomogNat (α ∘ Fin.castSucc) k * z ^ k * (α (Fin.last n) * z) ^ (d - k)
        = completeHomogNat (α ∘ Fin.castSucc) k * α (Fin.last n) ^ (d - k) *
            (z ^ k * z ^ (d - k)) := by
          rw [mul_pow]
          ring
      _ = completeHomogNat (α ∘ Fin.castSucc) k * α (Fin.last n) ^ (d - k) * z ^ d := by
          rw [← pow_add, hkd]
/-- Homogeneity $s_\lambda^{(n)}(c \alpha) = c^{|\lambda|} s_\lambda^{(n)}(\alpha)$. -/
theorem schurPoly_smul (n m : ℕ) (c : ℂ) (α : Fin n → ℂ) (lam : DomCoweight m) :
    schurPoly n m (fun i ↦ c * α i) lam = c ^ coweightDeg lam * schurPoly n m α lam := by
  unfold schurPoly
  rw [← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.of _), Matrix.det_apply,
    Matrix.det_apply, mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [mul_left_comm]
  congr 1
  by_cases hneg : ∃ r : Fin m, ((lam r : ℤ) + (r.val : ℤ) - ((σ r).val : ℤ)) < 0
  · obtain ⟨r₀, hr₀⟩ := hneg
    rw [prod_eq_zero (mem_univ r₀) (by simp only [completeHomog, hr₀, ↓reduceIte]),
      prod_eq_zero (mem_univ r₀) (by simp only [completeHomog, hr₀, ↓reduceIte]), mul_zero]
  · push Not at hneg
    have hterm : ∀ r : Fin m,
        completeHomog (fun i ↦ c * α i) ((lam r : ℤ) + (r.val : ℤ) - ((σ r).val : ℤ)) =
          c ^ ((lam r : ℤ) + (r.val : ℤ) - ((σ r).val : ℤ)).natAbs *
            completeHomog α ((lam r : ℤ) + (r.val : ℤ) - ((σ r).val : ℤ)) := fun r ↦ by
      simp only [completeHomog, not_lt.mpr (hneg r), ↓reduceIte, completeHomogNat_smul]
    simp_rw [hterm, prod_mul_distrib, prod_pow_eq_pow_sum]
    congr 2
    refine Nat.cast_injective (R := ℤ) ?_
    rw [Nat.cast_sum]
    simp_rw [fun r ↦ Int.natAbs_of_nonneg (hneg r), sum_sub_distrib, sum_add_distrib,
      Equiv.sum_comp σ (fun r : Fin m ↦ (r.val : ℤ)), add_sub_cancel_right]
    simp [coweightDeg]
theorem schurPoly_rank_one_eq_completeHomogNat {n : ℕ} (α : Fin n → ℂ) (lam : DomCoweight 1) :
    schurPoly n 1 α lam = completeHomogNat α (lam 0) := by
  unfold schurPoly
  rw [Matrix.det_unique]
  simp [completeHomog]
private lemma coweightRectExtend_apply_lt {n m : ℕ} (hmn : m ≤ n) (lam : DomCoweight m)
    {i : Fin n} (hi : i.val < n - m) : coweightRectExtend hmn lam i = 0 := by
  change (if h : n - m ≤ i.val then lam ⟨i.val - (n - m), _⟩ else 0) = 0
  simp [not_le_of_gt hi]
private lemma coweightRectExtend_apply_ge {n m : ℕ} (hmn : m ≤ n) (lam : DomCoweight m)
    {i : Fin n} (r : Fin m) (hir : i.val = n - m + r.val) :
    coweightRectExtend hmn lam i = lam r := by
  change (if h : n - m ≤ i.val then lam ⟨i.val - (n - m), _⟩ else 0) = lam r
  have hge : n - m ≤ i.val := by omega
  simp only [hge, ↓reduceDIte]
  exact congrArg lam (Fin.ext (by
    dsimp only
    omega))
theorem schurPoly_coweightRectExtend {n m : ℕ} (hmn : m ≤ n) (α : Fin n → ℂ)
    (lam : DomCoweight m) :
    schurPoly n n α (coweightRectExtend hmn lam) = schurPoly n m α lam := by
  unfold schurPoly
  let eqv : Fin (n - m) ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hmn))
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c ↦
    completeHomog α ((coweightRectExtend hmn lam r : ℤ) + (r.val : ℤ) - (c.val : ℤ))
  let L : Matrix (Fin (n - m)) (Fin (n - m)) ℂ := Matrix.of fun r c ↦
    completeHomog α ((r.val : ℤ) - (c.val : ℤ))
  let B : Matrix (Fin m) (Fin (n - m)) ℂ := Matrix.of fun r c ↦ M (eqv (.inr r)) (eqv (.inl c))
  let R_blk : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r c ↦
    completeHomog α ((lam r : ℤ) + (r.val : ℤ) - (c.val : ℤ))
  have hsub : M.submatrix eqv eqv = Matrix.fromBlocks L 0 B R_blk := Matrix.ext fun i j ↦ by
    rcases i with i₁ | i₂
    · have hv1 : (eqv (.inl i₁)).val = i₁.val := by simp [eqv]
      have hc0 : coweightRectExtend hmn lam (eqv (.inl i₁)) = 0 :=
        coweightRectExtend_apply_lt hmn lam (hv1 ▸ i₁.isLt)
      rcases j with j₁ | j₂
      · have hv2 : (eqv (.inl j₁)).val = j₁.val := by simp [eqv]
        simp [M, L, hc0, hv1, hv2]
      · have hv2 : (eqv (.inr j₂)).val = n - m + j₂.val := by simp [eqv]
        have hlt := i₁.isLt
        have hneg : (0 : ℤ) + (i₁.val : ℤ) - ((n - m + j₂.val : ℕ) : ℤ) < 0 := by omega
        simp only [Matrix.submatrix_apply, M, Matrix.of_apply, hc0, hv1, hv2, Nat.cast_zero,
          completeHomog, hneg, ↓reduceIte, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · rcases j with j₁ | j₂
      · rfl
      · have hv1 : (eqv (.inr i₂)).val = n - m + i₂.val := by simp [eqv]
        have hv2 : (eqv (.inr j₂)).val = n - m + j₂.val := by simp [eqv]
        have hcr : coweightRectExtend hmn lam (eqv (.inr i₂)) = lam i₂ :=
          coweightRectExtend_apply_ge hmn lam i₂ hv1
        simp only [Matrix.submatrix_apply, M, R_blk, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          hcr, hv1, hv2]
        congr 1
        push_cast
        ring
  have hL_low : L.IsLowerTriangular := fun r c hrc ↦ by
    have hlt : r.val < c.val := hrc
    simp only [L, Matrix.of_apply, completeHomog, show (r.val : ℤ) - (c.val : ℤ) < 0 by omega,
      ↓reduceIte]
  have hL_det : L.det = 1 := (Matrix.det_of_isLowerTriangular L hL_low).trans
    (prod_eq_one fun _ _ ↦ by simp [L, completeHomog])
  rw [← Matrix.det_submatrix_equiv_self eqv, hsub, Matrix.det_fromBlocks_zero₁₂, hL_det, one_mul]
/-- Exact Iwasawa–Casselman–Shalika exponent shift (Cogdell 2004, p. 43). -/
theorem casselmanShalika_iwasawa_weight_cancel {n m : ℕ} (hmn : m ≤ n) (lam : DomCoweight m) :
    2 * (borelHalfModulusExp (coweightRectExtend hmn lam) - borelHalfModulusExp lam) =
      ((n : ℝ) - (m : ℝ)) * (coweightDeg lam : ℝ) := by
  unfold borelHalfModulusExp
  let eqv : Fin (n - m) ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hmn))
  have hsum_n : ∑ i : Fin n, (2 * (i.val : ℝ) + 1 - (n : ℝ)) * (coweightRectExtend hmn lam i : ℝ) =
      ∑ r : Fin m, (2 * (((n - m : ℕ) : ℝ) + (r.val : ℝ)) + 1 - (n : ℝ)) * (lam r : ℝ) := by
    rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type]
    have hz : ∑ i₁ : Fin (n - m), (2 * ((eqv (.inl i₁)).val : ℝ) + 1 - (n : ℝ)) *
          (coweightRectExtend hmn lam (eqv (.inl i₁)) : ℝ) = 0 := sum_eq_zero fun i₁ _ ↦ by
        have hv1 : (eqv (.inl i₁)).val = i₁.val := by simp [eqv]
        rw [coweightRectExtend_apply_lt hmn lam (hv1 ▸ i₁.isLt)]
        simp
    rw [hz, zero_add]
    refine sum_congr rfl fun r _ ↦ ?_
    have hv1 : (eqv (.inr r)).val = n - m + r.val := by simp [eqv]
    rw [coweightRectExtend_apply_ge hmn lam r hv1, hv1]
    push_cast
    ring
  rw [hsum_n]
  have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
  have hdiff : ∑ r : Fin m, (2 * (((n - m : ℕ) : ℝ) + (r.val : ℝ)) + 1 - (n : ℝ)) * (lam r : ℝ) -
      ∑ r : Fin m, (2 * (r.val : ℝ) + 1 - (m : ℝ)) * (lam r : ℝ) =
      ((n : ℝ) - (m : ℝ)) * ∑ r : Fin m, (lam r : ℝ) := by
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by
      rw [hnm_cast]
      ring
  unfold coweightDeg
  rw [Nat.cast_sum]
  linarith
/-- Reduction of the dominant-coweight Casselman–Shalika summand to
$s_\lambda^{(n)}(\alpha) s_\lambda^{(m)}(\beta) q^{-s|\lambda|}$ for all $m \le n$. -/
theorem casselmanShalikaZetaTerm_eq_schur_mul {n m : ℕ} (hmn : m ≤ n) {q : ℝ} (hq : 0 < q)
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) (lam : DomCoweight m) :
    casselmanShalikaZetaTerm hmn q α β s lam =
      schurPoly n m α lam * schurPoly m m β lam * (q : ℂ) ^ (-s * (coweightDeg lam : ℂ)) := by
  unfold casselmanShalikaZetaTerm casselmanShalikaVal iwasawaTorusWeight
  rw [schurPoly_coweightRectExtend hmn α lam]
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have h1 : borelHalfModulusExp (coweightRectExtend hmn lam) - borelHalfModulusExp lam =
      ((n : ℝ) - (m : ℝ)) / 2 * (coweightDeg lam : ℝ) := by
    linarith [casselmanShalika_iwasawa_weight_cancel hmn lam]
  have hc : (((borelHalfModulusExp (coweightRectExtend hmn lam) -
      borelHalfModulusExp lam : ℝ) : ℂ)) =
      ((((n : ℝ) - (m : ℝ)) / 2 : ℂ)) * (coweightDeg lam : ℂ) := by exact_mod_cast h1
  have hexp : ((-borelHalfModulusExp (coweightRectExtend hmn lam) : ℝ) : ℂ) +
      ((-borelHalfModulusExp lam : ℝ) : ℂ) + ((2 * borelHalfModulusExp lam : ℝ) : ℂ) +
      (-(s - (((n : ℝ) - (m : ℝ)) / 2 : ℂ)) * (coweightDeg lam : ℂ)) =
      -s * (coweightDeg lam : ℂ) := by
    push_cast at hc ⊢
    linear_combination -hc
  calc (q : ℂ) ^ ((-borelHalfModulusExp (coweightRectExtend hmn lam) : ℝ) : ℂ) *
        schurPoly n m α lam *
        ((q : ℂ) ^ ((-borelHalfModulusExp lam : ℝ) : ℂ) * schurPoly m m β lam) *
        (q : ℂ) ^ ((2 * borelHalfModulusExp lam : ℝ) : ℂ) *
        (q : ℂ) ^ (-(s - (((n : ℝ) - (m : ℝ)) / 2 : ℂ)) * (coweightDeg lam : ℂ))
      = schurPoly n m α lam * schurPoly m m β lam *
          ((q : ℂ) ^ ((-borelHalfModulusExp (coweightRectExtend hmn lam) : ℝ) : ℂ) *
            (q : ℂ) ^ ((-borelHalfModulusExp lam : ℝ) : ℂ) *
            (q : ℂ) ^ ((2 * borelHalfModulusExp lam : ℝ) : ℂ) *
            (q : ℂ) ^ (-(s - (((n : ℝ) - (m : ℝ)) / 2 : ℂ)) * (coweightDeg lam : ℂ))) := by ring
    _ = _ := by
        rw [← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0,
          hexp]
private lemma tsum_pi_prod {m : ℕ} (F : Fin m → ℕ → ℂ)
    (hF : ∀ c : Fin m, Summable (fun k : ℕ ↦ ‖F c k‖)) :
    Summable (fun I : Fin m → ℕ ↦ ‖∏ c : Fin m, F c (I c)‖) ∧
      (∑' I : Fin m → ℕ, ∏ c : Fin m, F c (I c)) = ∏ c : Fin m, ∑' k : ℕ, F c k := by
  induction m with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    have hu : (univ : Finset (Fin 0 → ℕ)) = {Fin.elim0} := by
      ext x
      simp only [mem_univ, mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [tsum_fintype, hu, sum_singleton, Fintype.prod_empty, Fintype.prod_empty]
  | succ m ih =>
    obtain ⟨hsum1, hprod1⟩ := ih (fun c ↦ F c.castSucc) (fun c ↦ hF c.castSucc)
    have hsum2 := hF (Fin.last m)
    let e : (Fin (m + 1) → ℕ) ≃ (Fin m → ℕ) × ℕ := ⟨fun I ↦ (I ∘ Fin.castSucc, I (Fin.last m)),
       fun p c ↦ if h : c.val < m then p.1 ⟨c.val, h⟩ else p.2,
       fun I ↦ funext fun c ↦ (Fin.eq_castSucc_or_eq_last c).elim
         (fun ⟨c', hc⟩ ↦ by simp [hc, c'.isLt]) (fun hc ↦ by simp [hc]),
       fun _ ↦ Prod.ext (funext fun c ↦ by simp [c.isLt]) (by simp)⟩
    have hpeq : ∀ p : (Fin m → ℕ) × ℕ, ∏ c : Fin (m + 1), F c (e.symm p c) =
          (∏ c : Fin m, F c.castSucc (p.1 c)) * F (Fin.last m) p.2 := fun p ↦ by
      rw [Fin.prod_univ_castSucc]
      exact congrArg₂ (· * ·) (prod_congr rfl fun c _ ↦ by simp [e, c.isLt]) (by simp [e])
    have hsn1 : Summable (fun I : Fin m → ℕ ↦ ‖‖∏ c : Fin m, F c.castSucc (I c)‖‖) := by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hsum1
    have hsn2 : Summable (fun k : ℕ ↦ ‖‖F (Fin.last m) k‖‖) := by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hsum2
    refine ⟨e.symm.summable_iff.mp ((summable_mul_of_summable_norm hsn1 hsn2).congr fun p ↦ by
      dsimp only [Function.comp_def]
      rw [hpeq p, norm_mul]), ?_⟩
    rw [← e.symm.tsum_eq]
    simp_rw [hpeq]
    rw [← tsum_mul_tsum_of_summable_norm hsum1 hsum2, hprod1, Fin.prod_univ_castSucc]
private def completeHomogReal : {k : ℕ} → (Fin k → ℝ) → ℕ → ℝ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, γ, d =>
      ∑ r ∈ range (d + 1), completeHomogReal (γ ∘ Fin.castSucc) r * (γ (Fin.last _)) ^ (d - r)
private lemma completeHomogNat_ofReal : ∀ {k : ℕ} (γ : Fin k → ℝ) (d : ℕ),
      completeHomogNat (fun i ↦ (γ i : ℂ)) d = (completeHomogReal γ d : ℂ)
  | 0, _, 0 => by simp [completeHomogNat, completeHomogReal]
  | 0, _, _ + 1 => by simp [completeHomogNat, completeHomogReal]
  | _ + 1, γ, d => by
      simp only [completeHomogNat, completeHomogReal, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_pow]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [← completeHomogNat_ofReal (γ ∘ Fin.castSucc) r]
      rfl
private lemma completeHomogReal_nonneg_and_le :
    ∀ {k : ℕ} (γ : Fin k → ℝ), (∀ i, 0 ≤ γ i) → ∀ d : ℕ,
      0 ≤ completeHomogReal γ d ∧ ∀ i : Fin k, (γ i) ^ d ≤ completeHomogReal γ d
  | 0, _, _, 0 => ⟨by simp [completeHomogReal], fun i ↦ Fin.elim0 i⟩
  | 0, _, _, _ + 1 => ⟨by simp [completeHomogReal], fun i ↦ Fin.elim0 i⟩
  | k + 1, γ, hγ, d => by
      have hih := fun r ↦ completeHomogReal_nonneg_and_le (γ ∘ Fin.castSucc)
        (fun i ↦ hγ i.castSucc) r
      have hnn : ∀ r : ℕ, 0 ≤ completeHomogReal (γ ∘ Fin.castSucc) r *
          (γ (Fin.last k)) ^ (d - r) := fun r ↦
        mul_nonneg (hih r).1 (pow_nonneg (hγ (Fin.last k)) _)
      refine ⟨sum_nonneg fun r _ ↦ hnn r, fun i ↦ ?_⟩
      simp only [completeHomogReal]
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · exact le_trans (by simpa using (hih d).2 i')
          (single_le_sum (fun r _ ↦ hnn r) (mem_range.mpr (Nat.lt_succ_self d)))
      · refine le_trans ?_ (single_le_sum (fun r _ ↦ hnn r) (mem_range.mpr (Nat.zero_lt_succ d)))
        have hc := completeHomogNat_ofReal (γ ∘ Fin.castSucc) 0
        rw [completeHomogNat_zero] at hc
        simp [Complex.ofReal_injective hc.symm]
private lemma satake_factor_norm_lt {n m : ℕ} {q : ℝ} (hq : 0 < q) {α : Fin n → ℂ}
    {β : Fin m → ℂ} {s : ℂ}
    (hconv : ∀ (i : Fin n) (j : Fin m), ‖α i * β j‖ * q ^ (-s.re) < 1) (j : Fin m) (i : Fin n) :
    ‖α i * (β j * (q : ℂ) ^ (-s))‖ < 1 := by
  rw [← mul_assoc, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re]
  exact hconv i j
/-- Absolute convergence of $\Psi_v(s, \alpha, \beta; q)$ on
$\|\alpha_i \beta_j\| q^{-\mathrm{Re}(s)} < 1$ for all $n, m \in \mathbb{N}$. -/
theorem summable_unramifiedLocalZeta {n m : ℕ} {q : ℝ} (hq : 1 < q)
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ)
    (hconv : ∀ (i : Fin n) (j : Fin m), ‖α i * β j‖ * q ^ (-s.re) < 1) :
    Summable (fun κ : Fin m → ℕ ↦ ‖unramifiedLocalZetaTerm q α β s κ‖) :=
  (tsum_pi_prod (fun j d ↦ completeHomogNat α d * (β j * (q : ℂ) ^ (-s)) ^ d) fun j ↦
    summable_completeHomogNat_mul_pow α _
      (satake_factor_norm_lt (lt_trans zero_lt_one hq) hconv j)).1
/-- All-rank unramified local Rankin–Selberg Cauchy Euler-factor identity
(Jacquet–Shalika 1981, §2.5, Cogdell 2004, Proposition 4.1). -/
theorem unramifiedLocalZeta_eq_localRankinEulerFactor {n m : ℕ}
    {q : ℝ} (hq : 1 < q) (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ)
    (hconv : ∀ (i : Fin n) (j : Fin m), ‖α i * β j‖ * q ^ (-s.re) < 1) :
    unramifiedLocalZeta q α β s = localRankinEulerFactor n m q α β s := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  unfold unramifiedLocalZeta unramifiedLocalZetaTerm localRankinEulerFactor
  rw [(tsum_pi_prod (fun j d ↦ completeHomogNat α d * (β j * (q : ℂ) ^ (-s)) ^ d) fun j ↦
    summable_completeHomogNat_mul_pow α _ (satake_factor_norm_lt hq0 hconv j)).2]
  have hcol : ∀ j : Fin m, (∑' d : ℕ, completeHomogNat α d * (β j * (q : ℂ) ^ (-s)) ^ d) =
        ∏ i : Fin n, (1 - α i * β j * (q : ℂ) ^ (-s))⁻¹ := fun j ↦ by
    rw [(tsum_completeHomogNat_mul_pow α _ (satake_factor_norm_lt hq0 hconv j)).tsum_eq]
    exact prod_congr rfl fun i _ ↦ by rw [mul_assoc]
  simp_rw [hcol]
  exact prod_comm
private lemma two_cpow_neg_one : ((2 : ℝ) : ℂ) ^ (-1 : ℂ) = 1 / 2 := by
  rw [show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
  norm_num
private lemma two_cpow_neg_two : ((2 : ℝ) : ℂ) ^ (-2 : ℂ) = 1 / 4 := by
  rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
  norm_num
private lemma two_rpow_neg_two : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  norm_num
/-- Concrete $(n, m) = (1, 1)$ evaluation: $\Psi_v(1, (1), (1); 2) = 2$. -/
theorem unramifiedLocalZeta_gl1_gl1_eval : unramifiedLocalZeta 2 ![1] ![1] 1 = 2 := by
  rw [unramifiedLocalZeta_eq_localRankinEulerFactor one_lt_two]
  · unfold localRankinEulerFactor
    rw [Fin.prod_univ_one, Fin.prod_univ_one, two_cpow_neg_one]
    norm_num
  · intro i j
    fin_cases i
    fin_cases j
    rw [Complex.one_re, show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
/-- Concrete $(n, m) = (2, 2)$ evaluation: $\Psi_v(2, (1, -1), (1, 1); 2) = 256 / 225$. -/
theorem unramifiedLocalZeta_gl2_gl2_eval :
    unramifiedLocalZeta 2 ![1, -1] ![1, 1] 2 = 256 / 225 := by
  rw [unramifiedLocalZeta_eq_localRankinEulerFactor one_lt_two]
  · unfold localRankinEulerFactor
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, two_cpow_neg_two]
    norm_num
  · intro i j
    have hn1 : ‖(![1, (-1 : ℂ)] i * ![1, (1 : ℂ)] j)‖ = 1 := by
      fin_cases i
      · fin_cases j
        · norm_num
        · norm_num
      · fin_cases j
        · norm_num
        · norm_num
    rw [hn1, show (2 : ℂ).re = 2 by norm_num, two_rpow_neg_two]
    norm_num
/-- Concrete $(n, m) = (3, 2)$ evaluation: $\Psi_v(2, (1, 1, -1), (1, -1); 2) = 4096 / 3375$. -/
theorem unramifiedLocalZeta_gl3_gl2_eval :
    unramifiedLocalZeta 2 ![1, 1, -1] ![1, -1] 2 = 4096 / 3375 := by
  rw [unramifiedLocalZeta_eq_localRankinEulerFactor one_lt_two]
  · unfold localRankinEulerFactor
    simp only [Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, two_cpow_neg_two]
    norm_num
  · intro i j
    have hn1 : ‖(![1, 1, (-1 : ℂ)] i * ![1, (-1 : ℂ)] j)‖ = 1 := by
      fin_cases i
      · fin_cases j
        · norm_num
        · norm_num
      · fin_cases j
        · norm_num
        · norm_num
      · fin_cases j
        · norm_num
        · norm_num
    rw [hn1, show (2 : ℂ).re = 2 by norm_num, two_rpow_neg_two]
    norm_num
/-- Sharpness of the Satake convergence region: divergence when $\alpha_{i_0} \beta_{j_0}
q^{-\mathrm{Re}(s)} \ge 1$. -/
theorem not_summable_unramifiedLocalZeta_of_one_le {n m : ℕ}
    {q : ℝ} (hq : 1 < q) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) {β : Fin m → ℝ}
    (hβ : ∀ j, 0 ≤ β j) {s : ℂ} (i₀ : Fin n) (j₀ : Fin m) (hdiv : 1 ≤ α i₀ * β j₀ * q ^ (-s.re)) :
    ¬ Summable (unramifiedLocalZetaTerm q (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) s) := by
  classical
  intro hsum
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let ray : ℕ → Fin m → ℕ := fun d j ↦ if j = j₀ then d else 0
  have hray_inj : Function.Injective ray := fun d₁ d₂ heq ↦ by
    simpa [ray] using congrFun heq j₀
  have hval : ∀ d : ℕ, unramifiedLocalZetaTerm q (fun i ↦ (α i : ℂ))
      (fun j ↦ (β j : ℂ)) s (ray d) =
      completeHomogNat (fun i ↦ (α i : ℂ)) d * ((β j₀ : ℂ) * (q : ℂ) ^ (-s)) ^ d := fun d ↦ by
    unfold unramifiedLocalZetaTerm
    rw [prod_eq_single j₀]
    · simp [ray]
    · exact fun j _ hj ↦ by simp [ray, hj]
    · exact fun hm ↦ absurd (mem_univ j₀) hm
  have hge1 : ∀ d : ℕ, 1 ≤ ‖unramifiedLocalZetaTerm q (fun i ↦ (α i : ℂ))
      (fun j ↦ (β j : ℂ)) s (ray d)‖ := fun d ↦ by
    rw [hval d, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ j₀),
      Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
    have hbα := completeHomogReal_nonneg_and_le α hα d
    have hnα : (α i₀) ^ d ≤ ‖completeHomogNat (fun i ↦ (α i : ℂ)) d‖ := by
      rw [completeHomogNat_ofReal α d, Complex.norm_real, Real.norm_of_nonneg hbα.1]
      exact hbα.2 i₀
    calc (1 : ℝ) = 1 ^ d := (one_pow d).symm
      _ ≤ (α i₀ * β j₀ * q ^ (-s.re)) ^ d := pow_le_pow_left₀ zero_le_one hdiv d
      _ = (α i₀) ^ d * (β j₀ * q ^ (-s.re)) ^ d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hnα
          (pow_nonneg (mul_nonneg (hβ j₀) (Real.rpow_nonneg hq0.le _)) d)
  have ht0 := (hsum.comp_injective hray_inj).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at ht0
  obtain ⟨N, hN⟩ := ht0 (1 / 2) (by norm_num)
  have hlt := hN N le_rfl
  rw [dist_zero_right] at hlt
  dsimp only [Function.comp_apply] at hlt
  linarith [hge1 N]
end NumberTheory.Automorphic.RectangularRankin
end
