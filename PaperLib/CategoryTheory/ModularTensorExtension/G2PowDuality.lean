module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2FundPowers

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nested Self-Duality, Ribbon Twist, and Contravariant Form on $U_v(\mathfrak{g}_2)$ Powers

Building on `G2FundPowers`, this module develops the pivotal duality, Drinfeld ribbon twist, and
diagonal contravariant form on tensor powers $P_n = V(\omega_1)^{\otimes n}$:

- Nested self-duality `(evPowHom n, coevPowHom n)` with reversal involution `revPow n`, snake
  equations, `g2SplitHom` compatibility, and base-change specialization via `mapMat`.
- Right adjoint mate `powMate` (strictly involutive on weight-preserving maps), left/right trace
  formulas `powLeftTrace`/`powRightTrace`, Drinfeld element `drinfeldPow`, and exact ribbon twist
  eigenvalue $v^{-\langle \mu, \mu + 2\rho \rangle_3}$ for `(drinfeldPow n)ᘁ` on any singular
  vector of weight $\mu$ in $P_n$.
- Diagonal contravariant form `g2PowFormWt` ($h^{\otimes n}$ with $h = (1,1,1,1+v^{-2},1,1,1)$)
  and its $\sigma$-adjointness for `actE` and `actF`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

/-! ### 1. Nested Self-Duality `(evPowHom, coevPowHom)`, Right Adjoint Mate, and Ribbon Twist -/

section NestedDuality

variable {F : Type*} [Field F]

/-- Product of fundamental evaluation coefficients across all $n$ tensor slots. -/
def evPowCoeff (v : Fˣ) : ∀ {n : ℕ}, g2FundPowIdx n → F
  | 0, _ => 1
  | _ + 1, (p, a) => evPowCoeff v p * g2FundEvCoeff v a

/-- Product of fundamental coevaluation coefficients across all $n$ tensor slots. -/
def coevPowCoeff (v : Fˣ) : ∀ {n : ℕ}, g2FundPowIdx n → F
  | 0, _ => 1
  | _ + 1, (p, a) => coevPowCoeff v p * g2FundCoevCoeff v a

lemma evPowCoeff_eq_prod (v : Fˣ) {n : ℕ} (p : g2FundPowIdx n) :
    evPowCoeff v p = ∏ i : Fin n, g2FundEvCoeff v (g2ToVec p i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨p, a⟩
    rw [Fin.prod_univ_castSucc]
    simp only [evPowCoeff, g2ToVec_succ, Fin.snoc_castSucc, Fin.snoc_last, ih p]

lemma coevPowCoeff_eq_prod (v : Fˣ) {n : ℕ} (p : g2FundPowIdx n) :
    coevPowCoeff v p = ∏ i : Fin n, g2FundCoevCoeff v (g2ToVec p i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨p, a⟩
    rw [Fin.prod_univ_castSucc]
    simp only [coevPowCoeff, g2ToVec_succ, Fin.snoc_castSucc, Fin.snoc_last, ih p]

lemma evPowCoeff_peelLeft (v : Fˣ) {n : ℕ} (q : g2FundPowIdx (n + 1)) :
    evPowCoeff v q =
      g2FundEvCoeff v (peelLeftEquiv n q).1 * evPowCoeff v (peelLeftEquiv n q).2 := by
  rw [evPowCoeff_eq_prod, evPowCoeff_eq_prod, Fin.prod_univ_succ]
  rw [g2ToVec_peelLeft_fst]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [g2ToVec_peelLeft_snd]

lemma evPowCoeff_split (v : Fˣ) {m n : ℕ} (p : g2FundPowIdx (m + n)) :
    evPowCoeff v p =
      evPowCoeff v (g2SplitEquiv m n p).1 * evPowCoeff v (g2SplitEquiv m n p).2 := by
  rw [evPowCoeff_eq_prod, evPowCoeff_eq_prod, evPowCoeff_eq_prod, Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [g2ToVec_split_left]
  · exact Finset.prod_congr rfl fun j _ ↦ by rw [g2ToVec_split_right]

lemma coevPowCoeff_split (v : Fˣ) {m n : ℕ} (p : g2FundPowIdx (m + n)) :
    coevPowCoeff v p =
      coevPowCoeff v (g2SplitEquiv m n p).1 * coevPowCoeff v (g2SplitEquiv m n p).2 := by
  rw [coevPowCoeff_eq_prod, coevPowCoeff_eq_prod, coevPowCoeff_eq_prod, Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [g2ToVec_split_left]
  · exact Finset.prod_congr rfl fun j _ ↦ by rw [g2ToVec_split_right]

lemma evPowCoeff_castIdx (v : Fˣ) {a b : ℕ} (h : a = b) (p : g2FundPowIdx a) :
    evPowCoeff v (g2CastIdx h p) = evPowCoeff v p := by
  subst h; rfl

lemma coevPowCoeff_castIdx (v : Fˣ) {a b : ℕ} (h : a = b) (p : g2FundPowIdx a) :
    coevPowCoeff v (g2CastIdx h p) = coevPowCoeff v p := by
  subst h; rfl

private lemma g2FundEvCoeff_rev (v : Fˣ) (a : Fin 7) :
    g2FundEvCoeff v (g2FundRev a) =
      (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2FundWt a)) * g2FundEvCoeff v a := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases a <;>
    simp only [g2FundEvCoeff_def, g2FundRev_def, g2FundWt_def, g2WeightForm3_eq] <;>
    norm_num <;> field_simp

private lemma g2FundEvCoeff_mul_coevCoeff_rev {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (a : Fin 7) :
    g2FundEvCoeff v a * g2FundCoevCoeff v (g2FundRev a) = 1 := by
  have h := g2Fund_snake_left hv2 a a
  rw [Finset.sum_eq_single (g2FundRev a)
    (fun b _ hne ↦ by simp [g2FundEv_single, hne])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at h
  simpa [g2FundEv_single, g2FundCoev_apply, g2FundRev_rev] using h

private lemma g2FundCoevCoeff_mul_evCoeff_rev {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (a : Fin 7) :
    g2FundCoevCoeff v a * g2FundEvCoeff v (g2FundRev a) = 1 := by
  have h := g2Fund_snake_right hv2 a a
  rw [Finset.sum_eq_single (g2FundRev a)
    (fun b _ hne ↦ by simp [g2FundCoev_apply, hne])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at h
  simpa [g2FundEv_single, g2FundCoev_apply, g2FundRev_rev] using h

lemma evPowCoeff_rev (v : Fˣ) {n : ℕ} (p : g2FundPowIdx n) :
    evPowCoeff v (revPow n p) =
      (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt p)) * evPowCoeff v p := by
  induction n with
  | zero => simp [evPowCoeff, g2PowWt_zero, g2WeightForm3_eq]
  | succ n ih =>
    rcases p with ⟨p, a⟩
    rw [evPowCoeff_peelLeft]
    have hpl : peelLeftEquiv n (revPow (n + 1) (p, a)) = (g2FundRev a, revPow n p) := by
      change peelLeftEquiv n ((peelLeftEquiv n).symm (g2FundRev a, revPow n p)) = _
      exact Equiv.apply_symm_apply _ _
    rw [hpl, g2FundEvCoeff_rev, ih p]
    simp only [evPowCoeff, g2PowWt_succ]
    have hexp : 2 * g2WeightForm3 (1, 1) (g2PowWt p + g2FundWt a) =
        2 * g2WeightForm3 (1, 1) (g2FundWt a) + 2 * g2WeightForm3 (1, 1) (g2PowWt p) := by
      simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
    rw [hexp, zpow_add₀ v.ne_zero]; ring

lemma coevPowCoeff_mul_evPowCoeff {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) {n : ℕ}
    (p : g2FundPowIdx n) :
    coevPowCoeff v p * evPowCoeff v p =
      (v : F) ^ (-2 * g2WeightForm3 (1, 1) (g2PowWt p)) := by
  induction n with
  | zero => simp [coevPowCoeff, evPowCoeff, g2PowWt_zero, g2WeightForm3_eq]
  | succ n ih =>
    rcases p with ⟨p, a⟩
    simp only [coevPowCoeff, evPowCoeff, g2PowWt_succ]
    have hmul : (coevPowCoeff v p * g2FundCoevCoeff v a) * (evPowCoeff v p * g2FundEvCoeff v a) =
        (coevPowCoeff v p * evPowCoeff v p) * (g2FundCoevCoeff v a * g2FundEvCoeff v a) := by ring
    rw [hmul, ih p, g2FundCoevCoeff_mul_evCoeff hv2 a, ← zpow_add₀ v.ne_zero]
    congr 1
    rw [g2FundWt_rev]
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; ring

lemma evPowCoeff_mul_coevPowCoeff_rev {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) {n : ℕ}
    (p : g2FundPowIdx n) :
    evPowCoeff v p * coevPowCoeff v (revPow n p) = 1 := by
  rw [evPowCoeff_eq_prod, coevPowCoeff_eq_prod]
  have hrev : (∏ i : Fin n, g2FundCoevCoeff v (g2ToVec (revPow n p) i)) =
      ∏ i : Fin n, g2FundCoevCoeff v (g2FundRev (g2ToVec p i)) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
    simp only [Fin.revPerm_apply, g2ToVec_revPow]
  rw [hrev, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ g2FundEvCoeff_mul_coevCoeff_rev hv2 _

lemma coevPowCoeff_mul_evPowCoeff_rev {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) {n : ℕ}
    (p : g2FundPowIdx n) :
    coevPowCoeff v p * evPowCoeff v (revPow n p) = 1 := by
  rw [coevPowCoeff_eq_prod, evPowCoeff_eq_prod]
  have hrev : (∏ i : Fin n, g2FundEvCoeff v (g2ToVec (revPow n p) i)) =
      ∏ i : Fin n, g2FundEvCoeff v (g2FundRev (g2ToVec p i)) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
    simp only [Fin.revPerm_apply, g2ToVec_revPow]
  rw [hrev, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ g2FundCoevCoeff_mul_evCoeff_rev hv2 _

/-- Closed-form nested self-duality evaluation functional `(P_n ⊗ P_n) → 1`. -/
def evPowLin (v : Fˣ) (n : ℕ) :
    (g2FundPowIdx n × g2FundPowIdx n → F) →ₗ[F] (Unit → F) where
  toFun x _ := ∑ q : g2FundPowIdx n, evPowCoeff v q * x (q, revPow n q)
  map_add' x y := by funext (); simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext ()
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Closed-form nested self-duality coevaluation map `1 → (P_n ⊗ P_n)`. -/
def coevPowLin (v : Fˣ) (n : ℕ) :
    (Unit → F) →ₗ[F] (g2FundPowIdx n × g2FundPowIdx n → F) where
  toFun u pq := if pq.2 = revPow n pq.1 then coevPowCoeff v pq.1 * u () else 0
  map_add' x y := by funext pq; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    funext pq; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] lemma evPowLin_single (v : Fˣ) (n : ℕ) (q p : g2FundPowIdx n) :
    evPowLin v n (Pi.single (q, p) 1) () = if p = revPow n q then evPowCoeff v q else 0 := by
  change ∑ q' : g2FundPowIdx n,
      evPowCoeff v q' * (Pi.single (q, p) (1 : F) : g2FundPowIdx n × g2FundPowIdx n → F)
        (q', revPow n q') = _
  rw [Finset.sum_eq_single q]
  · by_cases h : p = revPow n q
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro q' _ hq'; simp [hq']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

@[simp] lemma coevPowLin_single (v : Fˣ) (n : ℕ) (p q : g2FundPowIdx n) :
    coevPowLin v n (Pi.single () 1) (p, q) = if q = revPow n p then coevPowCoeff v p else 0 := by
  change (if q = revPow n p then coevPowCoeff v p * (1 : F) else 0) = _
  simp

/-- Nested self-duality evaluation `P_n ⊗ P_n → 1` as a `G2ModHom` (`evPowLin v n`). -/
def evPowHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    ∀ n : ℕ, G2ModHom ((g2FundPow v hv hv2 n).tensor (g2FundPow v hv hv2 n))
      (G2WeightMod.trivial F v)
  | 0 => g2LeftUnitorHom (G2WeightMod.trivial F v)
  | n + 1 =>
      let Pn := g2FundPow v hv hv2 n
      let V := g2FundMod v hv hv2
      (g2FundEvHom hv hv2).comp <| ((G2ModHom.id V).tensor (g2LeftUnitorHom V)).comp <|
        ((G2ModHom.id V).tensor ((evPowHom hv hv2 n).tensor (G2ModHom.id V))).comp <|
        ((G2ModHom.id V).tensor (g2AssocInvHom Pn Pn V)).comp <|
        (g2AssocHom V Pn (Pn.tensor V)).comp <|
        ((peelLeftHom hv hv2 n).tensor (G2ModHom.id (Pn.tensor V)))

lemma evPowHom_toFun {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    (evPowHom hv hv2 n).toFun = evPowLin v n := by
  induction n with
  | zero =>
    refine linMap_ext_single (ι := g2FundPowIdx 0 × g2FundPowIdx 0) (κ := Unit)
      fun ⟨p, q⟩ u ↦ ?_
    rcases u with ⟨⟩
    rw [evPowLin_single]
    rcases p with ⟨⟩; rcases q with ⟨⟩; rfl
  | succ n ih =>
    let V := g2FundMod v hv hv2
    let idV : Module.End F (Fin 7 → F) := LinearMap.id
    let idP1 : Module.End F (g2FundPowIdx (n + 1) → F) := LinearMap.id
    let luV : (Unit × Fin 7 → F) →ₗ[F] (Fin 7 → F) := (g2LeftUnitorHom V).toFun
    let evN : (g2FundPowIdx n × g2FundPowIdx n → F) →ₗ[F] (Unit → F) :=
      (evPowHom hv hv2 n).toFun
    let peelN : (g2FundPowIdx (n + 1) → F) →ₗ[F] (Fin 7 × g2FundPowIdx n → F) :=
      (peelLeftHom hv hv2 n).toFun
    have hprev : evN = evPowLin v n := ih
    have hpeelN : peelN = permLin (peelLeftEquiv n) := peelLeftHom_toFun hv hv2 n
    refine linMap_ext_single
      (ι := g2FundPowIdx (n + 1) × g2FundPowIdx (n + 1)) (κ := Unit)
      fun ⟨q, pa⟩ u ↦ ?_
    rcases u with ⟨⟩
    change g2FundEvLin v (kronMap idV luV (kronMap idV (kronMap evN idV)
      (kronMap idV assocLinInv (assocLin (kronMap peelN idP1
        (Pi.single (q, pa) (1 : F))))))) () =
      evPowLin v (n + 1) (Pi.single (q, pa) 1) ()
    rw [hpeelN, hprev, evPowLin_single]
    have hk1 : kronMap (permLin (F := F) (peelLeftEquiv n)) idP1
        (Pi.single (q, pa) 1) = Pi.single (peelLeftEquiv n q, pa) 1 := by
      funext ⟨r, pa'⟩
      rw [kronMap_single, permLin_single]
      simp only [idP1, LinearMap.id_apply, Pi.single_apply, Prod.mk.injEq]
      by_cases h1 : r = peelLeftEquiv n q <;> by_cases h2 : pa' = pa <;> simp [h1, h2]
    rw [hk1]
    set b := (peelLeftEquiv n q).1
    set r := (peelLeftEquiv n q).2
    let p : g2FundPowIdx n := pa.1
    let a : Fin 7 := pa.2
    have hk2 : kronMap idV assocLinInv (Pi.single (b, (r, (p, a))) (1 : F)) =
        Pi.single (b, ((r, p), a)) 1 := by
      funext ⟨x, ⟨⟨y, z⟩, w⟩⟩; rw [kronMap_single, assocLinInv_single]
      by_cases h1 : x = b <;> by_cases h2 : y = r <;> by_cases h3 : z = p <;>
        by_cases h4 : w = a <;> simp [idV, h1, h2, h3, h4]
    have hk3 : kronMap idV (kronMap (evPowLin v n) idV)
        (Pi.single (b, ((r, p), a)) (1 : F)) =
        evPowLin v n (Pi.single (r, p) 1) () • Pi.single (b, ((), a)) 1 := by
      funext ⟨x, ⟨u, w⟩⟩; cases u; rw [kronMap_single, kronMap_single]
      by_cases h1 : x = b <;> by_cases h2 : w = a <;> simp [idV, h1, h2]
    have hk4 : kronMap idV luV (Pi.single (b, ((), a)) (1 : F)) = Pi.single (b, a) 1 := by
      funext ⟨x, w⟩; rw [kronMap_single]
      change (Pi.single b (1 : F) : Fin 7 → F) x *
          (Pi.single ((), a) (1 : F) : Unit × Fin 7 → F) ((), w) =
        (Pi.single (b, a) (1 : F) : Fin 7 × Fin 7 → F) (x, w)
      by_cases h1 : x = b <;> by_cases h2 : w = a <;> simp [h1, h2]
    change g2FundEvLin v (kronMap idV luV (kronMap idV (kronMap (evPowLin v n) idV)
      (kronMap idV assocLinInv (assocLin (Pi.single ((b, r), (p, a)) (1 : F)))))) () =
      if pa = revPow (n + 1) q then evPowCoeff v q else 0
    rw [assocLin_single, hk2, hk3, map_smul, map_smul, hk4, Pi.smul_apply, smul_eq_mul,
      evPowLin_single, g2FundEvLin_apply, g2FundEv_single]
    have hiff : pa = revPow (n + 1) q ↔ p = revPow n r ∧ a = g2FundRev b := by
      constructor
      · intro h
        have hq : peelLeftEquiv n q = (b, r) := rfl
        have hrev : revPow (n + 1) pa = q := by rw [h, revPow_revPow]
        have hpeel : peelLeftEquiv n (revPow (n + 1) pa) = (g2FundRev a, revPow n p) := by
          change peelLeftEquiv n ((peelLeftEquiv n).symm (g2FundRev a, revPow n p)) = _
          exact Equiv.apply_symm_apply _ _
        rw [hrev, hq] at hpeel
        rcases Prod.mk.inj hpeel with ⟨hb, hr⟩
        exact ⟨by rw [hr, revPow_revPow], by rw [hb, g2FundRev_rev]⟩
      · rintro ⟨hp, ha⟩
        have hq : q = (peelLeftEquiv n).symm (b, r) := (Equiv.symm_apply_apply _ _).symm
        rw [hq]
        have hrev : revPow (n + 1) pa = (peelLeftEquiv n).symm (b, r) := by
          change (peelLeftEquiv n).symm (g2FundRev a, revPow n p) = _
          rw [ha, hp, g2FundRev_rev, revPow_revPow]
        rw [← hrev]
        exact (revPow_revPow pa).symm
    by_cases hp : p = revPow n r
    · by_cases ha : a = g2FundRev b
      · have hpa : pa = revPow (n + 1) q := hiff.mpr ⟨hp, ha⟩
        simp only [hp, ha, hpa, ↓reduceIte]
        rw [evPowCoeff_peelLeft, mul_comm]
      · have hpa : pa ≠ revPow (n + 1) q := fun h ↦ ha (hiff.mp h).2
        simp only [ha, hpa, ↓reduceIte, mul_zero]
    · have hpa : pa ≠ revPow (n + 1) q := fun h ↦ hp (hiff.mp h).1
      simp only [hp, hpa, ↓reduceIte, zero_mul]

/-- Nested self-duality coevaluation `1 → P_n ⊗ P_n` as a `G2ModHom` (`coevPowLin`). -/
def coevPowHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    ∀ n : ℕ, G2ModHom (G2WeightMod.trivial F v)
      ((g2FundPow v hv hv2 n).tensor (g2FundPow v hv hv2 n))
  | 0 => g2LeftUnitorInvHom (G2WeightMod.trivial F v)
  | n + 1 =>
      let Pn := g2FundPow v hv hv2 n
      let V := g2FundMod v hv hv2
      ((G2ModHom.id (Pn.tensor V)).tensor (peelLeftInvHom hv hv2 n)).comp <|
        (g2AssocInvHom Pn V (V.tensor Pn)).comp <|
        ((G2ModHom.id Pn).tensor (g2AssocHom V V Pn)).comp <|
        ((G2ModHom.id Pn).tensor ((g2FundCoevHom hv hv2).tensor (G2ModHom.id Pn))).comp <|
        ((G2ModHom.id Pn).tensor (g2LeftUnitorInvHom Pn)).comp (coevPowHom hv hv2 n)

lemma coevPowHom_toFun {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    (coevPowHom hv hv2 n).toFun = coevPowLin v n := by
  induction n with
  | zero =>
    refine linMap_ext_single (ι := Unit) (κ := g2FundPowIdx 0 × g2FundPowIdx 0)
      fun u ⟨p, q⟩ ↦ ?_
    rcases u with ⟨⟩
    rw [coevPowLin_single]
    rcases p with ⟨⟩; rcases q with ⟨⟩; rfl
  | succ n ih =>
    let Pn := g2FundPow v hv hv2 n
    let idP : Module.End F (g2FundPowIdx n → F) := LinearMap.id
    let idP1 : Module.End F (g2FundPowIdx n × Fin 7 → F) := LinearMap.id
    let peelInvLin : (Fin 7 × g2FundPowIdx n → F) →ₗ[F] (g2FundPowIdx n × Fin 7 → F) :=
      permLin (peelLeftEquiv n).symm
    let luiP : (g2FundPowIdx n → F) →ₗ[F] (Unit × g2FundPowIdx n → F) :=
      (g2LeftUnitorInvHom Pn).toFun
    let coevN : (Unit → F) →ₗ[F] (g2FundPowIdx n × g2FundPowIdx n → F) :=
      (coevPowHom hv hv2 n).toFun
    have hprev : coevN = coevPowLin v n := ih
    refine linMap_ext_single
      (ι := Unit) (κ := g2FundPowIdx (n + 1) × g2FundPowIdx (n + 1))
      fun u ⟨pa, q⟩ ↦ ?_
    rcases u with ⟨⟩
    change (kronMap idP1 peelInvLin (assocLinInv
      (kronMap idP assocLin (kronMap idP (kronMap (g2FundCoevLin v) idP)
      (kronMap idP luiP (coevN (Pi.single () (1 : F)))))))) (pa, q) =
      coevPowLin v (n + 1) (Pi.single () 1) (pa, q)
    rw [hprev, coevPowLin_single]
    rcases pa with ⟨p, a⟩
    have hco : coevPowLin v n (Pi.single () 1) =
        ∑ x : g2FundPowIdx n, coevPowCoeff v x • Pi.single (x, revPow n x) (1 : F) := by
      funext ⟨x, y⟩
      simp only [coevPowLin_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single x]
      · by_cases hy : y = revPow n x <;> simp [hy]
      · intro x' _ hx'; simp [Ne.symm hx']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hco, map_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_apply]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have hstep (x y : g2FundPowIdx n) :
        kronMap idP luiP (Pi.single (x, y) (1 : F)) = Pi.single (x, ((), y)) 1 := by
      funext ⟨u, ⟨w₀, w⟩⟩; cases w₀; rw [kronMap_single]
      change (Pi.single x (1 : F) : g2FundPowIdx n → F) u *
          (Pi.single y (1 : F) : g2FundPowIdx n → F) w = _
      by_cases hu : u = x <;> by_cases hw : w = y <;> simp [hu, hw]
    have hterm (x : g2FundPowIdx n) :
        (kronMap idP1 peelInvLin (assocLinInv
          (kronMap idP assocLin (kronMap idP (kronMap (g2FundCoevLin v) idP)
          (kronMap idP luiP (Pi.single (x, revPow n x) (1 : F))))))) ((p, a), q) =
        (if p = x ∧ q = revPow (n + 1) (x, a) then g2FundCoevCoeff v a else 0) := by
      rw [hstep]
      have hk2 : kronMap idP (kronMap (g2FundCoevLin v) idP)
          (Pi.single (x, ((), revPow n x)) (1 : F)) =
          ∑ c : Fin 7, g2FundCoevCoeff v c •
            Pi.single (x, ((c, g2FundRev c), revPow n x)) (1 : F) := by
        funext ⟨u, ⟨⟨c₁, c₂⟩, w⟩⟩
        rw [kronMap_single, kronMap_single, g2FundCoevLin_single, g2FundCoev_apply,
          Finset.sum_apply]
        simp only [idP, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          Prod.mk.injEq]
        rw [Finset.sum_eq_single c₁]
        · by_cases hu : u = x <;> by_cases hc : c₂ = g2FundRev c₁ <;>
            by_cases hw : w = revPow n x <;> simp [hu, hc, hw]
        · intro c' _ hc'; simp [Ne.symm hc']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hk2, map_sum, map_sum, map_sum, Finset.sum_apply]
      simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
      have hsub (c : Fin 7) :
          (kronMap idP1 peelInvLin (assocLinInv
            (kronMap idP assocLin (Pi.single (x, ((c, g2FundRev c), revPow n x)) (1 : F)))))
            ((p, a), q) =
          if p = x ∧ a = c ∧ q = revPow (n + 1) (x, c) then 1 else 0 := by
        have ha1 : kronMap idP assocLin
            (Pi.single (x, ((c, g2FundRev c), revPow n x)) (1 : F)) =
            Pi.single (x, (c, (g2FundRev c, revPow n x))) 1 := by
          funext ⟨u, ⟨c1, ⟨c2, w⟩⟩⟩; rw [kronMap_single, assocLin_single]
          by_cases h1 : u = x <;> by_cases h2 : c1 = c <;>
            by_cases h3 : c2 = g2FundRev c <;> by_cases h4 : w = revPow n x <;>
            simp [idP, h1, h2, h3, h4]
        rw [ha1, assocLinInv_single, kronMap_single]
        change (Pi.single (x, c) (1 : F) : g2FundPowIdx n × Fin 7 → F) (p, a) *
            permLin (peelLeftEquiv n).symm (Pi.single (g2FundRev c, revPow n x) (1 : F)) q = _
        rw [permLin_single]
        change (Pi.single (x, c) (1 : F) : g2FundPowIdx n × Fin 7 → F) (p, a) *
            (Pi.single (revPow (n + 1) (x, c)) (1 : F) : g2FundPowIdx (n + 1) → F) q = _
        by_cases h1 : p = x <;> by_cases h2 : a = c <;>
          by_cases h3 : q = revPow (n + 1) (x, c) <;> simp [h1, h2, h3]
      simp_rw [hsub]
      rw [Finset.sum_eq_single a]
      · by_cases h1 : p = x <;> by_cases h2 : q = revPow (n + 1) (x, a) <;> simp [h1, h2]
      · intro c _ hca; simp [Ne.symm hca]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hterm]
    rw [Finset.sum_eq_single p]
    · by_cases hq : q = revPow (n + 1) (p, a)
      · simp only [hq, and_self, ↓reduceIte, coevPowCoeff]
      · simp only [hq, and_false, ↓reduceIte, mul_zero]
    · intro x _ hxp; simp [Ne.symm hxp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Left snake equation for `(evPowLin v n, coevPowLin v n)`. -/
theorem g2Pow_snake_left {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ)
    (a c : g2FundPowIdx n) :
    ∑ b : g2FundPowIdx n,
      evPowLin v n (Pi.single (a, b) 1) () * coevPowLin v n (Pi.single () 1) (b, c) =
      if c = a then 1 else 0 := by
  rw [Finset.sum_eq_single (revPow n a)
    (fun b _ hne ↦ by simp [evPowLin_single, hne])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp only [evPowLin_single, coevPowLin_single, revPow_revPow, ↓reduceIte]
  split_ifs with h
  · exact evPowCoeff_mul_coevPowCoeff_rev hv2 a
  · rw [mul_zero]

/-- Right snake equation for `(evPowLin v n, coevPowLin v n)`. -/
theorem g2Pow_snake_right {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ)
    (a c : g2FundPowIdx n) :
    ∑ b : g2FundPowIdx n,
      coevPowLin v n (Pi.single () 1) (a, b) * evPowLin v n (Pi.single (b, c) 1) () =
      if c = a then 1 else 0 := by
  rw [Finset.sum_eq_single (revPow n a)
    (fun b _ hne ↦ by simp [coevPowLin_single, hne])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp only [coevPowLin_single, evPowLin_single, revPow_revPow, ↓reduceIte]
  split_ifs with h
  · exact coevPowCoeff_mul_evPowCoeff_rev hv2 a
  · rw [mul_zero]

/-- `evPowLin v n` has all matrix entries in $\mathbb{Z}[v, v^{-1}]$. -/
theorem evPowLin_laurent (v : Fˣ) (n : ℕ) : IsLaurentMap v (evPowLin v n) := by
  have hmem : ∀ {m : ℕ} (q : g2FundPowIdx m), evPowCoeff v q ∈ laurentSubring v := by
    intro m; induction m with
    | zero => intro _; exact (laurentSubring v).one_mem
    | succ m ih =>
      intro ⟨q, a⟩
      refine (laurentSubring v).mul_mem (ih q) ?_
      have h := g2FundEvLin_laurent v (a, g2FundRev a) ()
      simpa [g2FundEvLin_apply, g2FundEv_single] using h
  intro ⟨q, p⟩ ()
  rw [evPowLin_single]
  split_ifs
  · exact hmem q
  · exact (laurentSubring v).zero_mem

/-- Base-change specialization of `evPowLin v n`. -/
theorem mapMat_evPowLin {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (n : ℕ) :
    mapMat φ (evPowLin v n)
      ((evPowLin_laurent v n).of_le (laurentSubring_le_of_mem hvR hvInvR)) =
      evPowLin v' n := by
  have hle := laurentSubring_le_of_mem hvR hvInvR
  have hEvR := (evPowLin_laurent v n).of_le hle
  have h1 (a : Fin 7) (ha : g2FundEvCoeff v a ∈ R) :
      φ ⟨g2FundEvCoeff v a, ha⟩ = g2FundEvCoeff v' a := by
    have hm := congrFun (congrArg (fun f ↦ f (Pi.single (a, g2FundRev a) (1 : F')))
      (mapMat_g2FundEvLin φ hvR hvInvR hφ)) ()
    rw [mapMat_single] at hm
    have hmem1 : g2FundEvLin v (Pi.single (a, g2FundRev a) 1) () ∈ R :=
      (g2FundEvLin_laurent v).of_le hle (a, g2FundRev a) ()
    have heq : (⟨g2FundEvLin v (Pi.single (a, g2FundRev a) 1) (), hmem1⟩ : R) =
        ⟨g2FundEvCoeff v a, ha⟩ := Subtype.ext (by simp [g2FundEvLin_apply, g2FundEv_single])
    rw [heq] at hm; simpa [g2FundEvLin_apply, g2FundEv_single] using hm
  have hcoeff : ∀ {m : ℕ} (q : g2FundPowIdx m) (hq : evPowCoeff v q ∈ R),
      φ ⟨evPowCoeff v q, hq⟩ = evPowCoeff v' q := by
    intro m; induction m with
    | zero =>
      intro _ hq
      rw [show (⟨evPowCoeff v _, hq⟩ : R) = 1 from Subtype.ext rfl, map_one]; rfl
    | succ m ih =>
      intro ⟨q, a⟩ hq
      have hq1 : evPowCoeff v q ∈ R := by
        have := (evPowLin_laurent v m).of_le hle (q, revPow m q) ()
        simpa [evPowLin_single] using this
      have ha1 : g2FundEvCoeff v a ∈ R := by
        have := (g2FundEvLin_laurent v).of_le hle (a, g2FundRev a) ()
        simpa [g2FundEvLin_apply, g2FundEv_single] using this
      rw [show (⟨evPowCoeff (n := m + 1) v (q, a), hq⟩ : R) =
          ⟨evPowCoeff v q, hq1⟩ * ⟨g2FundEvCoeff v a, ha1⟩ from Subtype.ext rfl,
        map_mul, ih q hq1, h1 a ha1]; rfl
  refine mapMat_eq_of_entries φ (evPowLin v n) hEvR (evPowLin v' n) fun ⟨q, p⟩ () ↦ ?_
  rw [evPowLin_single]
  by_cases hp : p = revPow n q
  · subst hp
    have hq : evPowCoeff v q ∈ R := by
      have := hEvR (q, revPow n q) (); simpa [evPowLin_single] using this
    simp only [↓reduceIte]
    rw [show (⟨evPowLin v n (Pi.single (q, revPow n q) 1) (),
        hEvR (q, revPow n q) ()⟩ : R) =
      ⟨evPowCoeff v q, hq⟩ from Subtype.ext (by simp [evPowLin_single]), hcoeff q hq]
  · simp only [hp, ↓reduceIte]
    rw [show (⟨evPowLin v n (Pi.single (q, p) 1) (), hEvR (q, p) ()⟩ : R) = 0 from
      Subtype.ext (by simp [evPowLin_single, hp]), map_zero]

/-- `coevPowLin v n` has entries in any subring `R` containing `v, v⁻¹, (v² + 1)⁻¹`. -/
theorem coevPowLin_hasMatEntries {R : Subring F} {v : Fˣ}
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R) (n : ℕ) :
    HasMatEntries R (coevPowLin v n) := by
  have hmem : ∀ {m : ℕ} (p : g2FundPowIdx m), coevPowCoeff v p ∈ R := by
    intro m; induction m with
    | zero => intro _; exact R.one_mem
    | succ m ih =>
      intro ⟨p, a⟩
      refine R.mul_mem (ih p) ?_
      have h := g2FundCoevLin_hasMatEntries hvR hvInvR hv2InvR () (a, g2FundRev a)
      simpa [g2FundCoevLin_single, g2FundCoev_apply] using h
  intro () ⟨p, q⟩
  rw [coevPowLin_single]
  split_ifs
  · exact hmem p
  · exact R.zero_mem

/-- Base-change specialization of `coevPowLin v n`. -/
theorem mapMat_coevPowLin {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R) (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (n : ℕ) :
    mapMat φ (coevPowLin v n) (coevPowLin_hasMatEntries hvR hvInvR hv2InvR n) =
      coevPowLin v' n := by
  have hCoR := coevPowLin_hasMatEntries hvR hvInvR hv2InvR n
  have h1 (a : Fin 7) (ha : g2FundCoevCoeff v a ∈ R) :
      φ ⟨g2FundCoevCoeff v a, ha⟩ = g2FundCoevCoeff v' a := by
    have hm := congrFun (congrArg (fun f ↦ f (Pi.single () (1 : F')))
      (mapMat_g2FundCoevLin φ hv2' hvR hvInvR hv2InvR hφ)) (a, g2FundRev a)
    rw [mapMat_single] at hm
    have hmem1 : g2FundCoevLin v (Pi.single () 1) (a, g2FundRev a) ∈ R :=
      g2FundCoevLin_hasMatEntries hvR hvInvR hv2InvR () (a, g2FundRev a)
    have heq : (⟨g2FundCoevLin v (Pi.single () 1) (a, g2FundRev a), hmem1⟩ : R) =
        ⟨g2FundCoevCoeff v a, ha⟩ :=
      Subtype.ext (by simp [g2FundCoevLin_single, g2FundCoev_apply])
    rw [heq] at hm; simpa [g2FundCoevLin_single, g2FundCoev_apply] using hm
  have hcoeff : ∀ {m : ℕ} (p : g2FundPowIdx m) (hp : coevPowCoeff v p ∈ R),
      φ ⟨coevPowCoeff v p, hp⟩ = coevPowCoeff v' p := by
    intro m; induction m with
    | zero =>
      intro _ hp
      rw [show (⟨coevPowCoeff v _, hp⟩ : R) = 1 from Subtype.ext rfl, map_one]; rfl
    | succ m ih =>
      intro ⟨p, a⟩ hp
      have hp1 : coevPowCoeff v p ∈ R := by
        have := coevPowLin_hasMatEntries hvR hvInvR hv2InvR m () (p, revPow m p)
        simpa [coevPowLin_single] using this
      have ha1 : g2FundCoevCoeff v a ∈ R := by
        have := g2FundCoevLin_hasMatEntries hvR hvInvR hv2InvR () (a, g2FundRev a)
        simpa [g2FundCoevLin_single, g2FundCoev_apply] using this
      rw [show (⟨coevPowCoeff (n := m + 1) v (p, a), hp⟩ : R) =
          ⟨coevPowCoeff v p, hp1⟩ * ⟨g2FundCoevCoeff v a, ha1⟩ from Subtype.ext rfl,
        map_mul, ih p hp1, h1 a ha1]; rfl
  refine mapMat_eq_of_entries φ (coevPowLin v n) hCoR (coevPowLin v' n) fun () ⟨p, q⟩ ↦ ?_
  rw [coevPowLin_single]
  by_cases hq : q = revPow n p
  · subst hq
    have hp : coevPowCoeff v p ∈ R := by
      have := hCoR () (p, revPow n p); simpa [coevPowLin_single] using this
    simp only [↓reduceIte]
    rw [show (⟨coevPowLin v n (Pi.single () 1) (p, revPow n p),
        hCoR () (p, revPow n p)⟩ : R) =
      ⟨coevPowCoeff v p, hp⟩ from Subtype.ext (by simp [coevPowLin_single]), hcoeff p hp]
  · simp only [hq, ↓reduceIte]
    rw [show (⟨coevPowLin v n (Pi.single () 1) (p, q), hCoR () (p, q)⟩ : R) = 0 from
      Subtype.ext (by simp [coevPowLin_single, hq]), map_zero]

/-- Right adjoint mate of a linear map `f : P_m → P_n` with respect to `(evPowLin, coevPowLin)`.
-/
def powMate (v : Fˣ) {m n : ℕ}
    (f : (g2FundPowIdx m → F) →ₗ[F] (g2FundPowIdx n → F)) :
    (g2FundPowIdx n → F) →ₗ[F] (g2FundPowIdx m → F) where
  toFun x p :=
    ∑ q : g2FundPowIdx n,
      evPowCoeff v q * coevPowCoeff v (revPow m p) *
        f (Pi.single (revPow m p) 1) (revPow n q) * x q
  map_add' x y := by funext p; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] lemma powMate_single (v : Fˣ) {m n : ℕ}
    (f : (g2FundPowIdx m → F) →ₗ[F] (g2FundPowIdx n → F))
    (q : g2FundPowIdx n) (p : g2FundPowIdx m) :
    powMate v f (Pi.single q 1) p =
      evPowCoeff v q * coevPowCoeff v (revPow m p) *
        f (Pi.single (revPow m p) 1) (revPow n q) := by
  change ∑ q' : g2FundPowIdx n,
      evPowCoeff v q' * coevPowCoeff v (revPow m p) *
        f (Pi.single (revPow m p) 1) (revPow n q') *
        (Pi.single q (1 : F) : g2FundPowIdx n → F) q' = _
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'; simp [Pi.single_eq_of_ne hq']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Evaluation adjointness: `evPow(f(x) ⊗ y) = evPow(x ⊗ fᘁ(y))` for weight-preserving `f`. -/
lemma evPowLin_powMate {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) {m n : ℕ}
    (f : (g2FundPowIdx m → F) →ₗ[F] (g2FundPowIdx n → F))
    (hwt : ∀ a b, f (Pi.single a 1) b ≠ 0 → g2PowWt b = g2PowWt a)
    (a : g2FundPowIdx m) (q : g2FundPowIdx n) :
    evPowLin v n (kronMap f LinearMap.id (Pi.single (a, q) 1)) () =
      evPowLin v m (kronMap LinearMap.id (powMate v f) (Pi.single (a, q) 1)) () := by
  change ∑ b : g2FundPowIdx n, evPowCoeff v b *
      (kronMap f (LinearMap.id : Module.End F (g2FundPowIdx n → F))
        (Pi.single (a, q) 1) (b, revPow n b)) =
    ∑ p : g2FundPowIdx m, evPowCoeff v p *
      (kronMap (LinearMap.id : Module.End F (g2FundPowIdx m → F)) (powMate v f)
        (Pi.single (a, q) 1) (p, revPow m p))
  simp_rw [kronMap_single, LinearMap.id_apply]
  rw [Finset.sum_eq_single (revPow n q)
    (fun b _ hne ↦ by
      have h' : revPow n b ≠ q := fun h ↦ hne (by rw [← h, revPow_revPow])
      rw [Pi.single_eq_of_ne h', mul_zero, mul_zero])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single a
    (fun p _ hne ↦ by rw [Pi.single_eq_of_ne hne, zero_mul, mul_zero])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  rw [revPow_revPow, Pi.single_eq_same, Pi.single_eq_same, mul_one, one_mul,
    powMate_single, revPow_revPow]
  by_cases h0 : f (Pi.single a 1) (revPow n q) = 0
  · simp [h0]
  · have hw := hwt a (revPow n q) h0
    rw [g2PowWt_revPow] at hw
    have hcoeff : evPowCoeff v a * (evPowCoeff v q * coevPowCoeff v a) =
        evPowCoeff v (revPow n q) := by
      have h1 := coevPowCoeff_mul_evPowCoeff hv2 a
      have h2 := evPowCoeff_rev v q
      have hwa : g2PowWt a = -g2PowWt q := hw.symm
      rw [hwa] at h1
      calc evPowCoeff v a * (evPowCoeff v q * coevPowCoeff v a)
          = (coevPowCoeff v a * evPowCoeff v a) * evPowCoeff v q := by ring
        _ = (v : F) ^ (-2 * g2WeightForm3 (1, 1) (-g2PowWt q)) * evPowCoeff v q := by rw [h1]
        _ = (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt q)) * evPowCoeff v q := by
            congr 2
            simp only [g2WeightForm3_eq, Prod.fst_neg, Prod.snd_neg]; ring
        _ = evPowCoeff v (revPow n q) := h2.symm
    calc evPowCoeff v (revPow n q) * f (Pi.single a 1) (revPow n q)
        = evPowCoeff v a * (evPowCoeff v q * coevPowCoeff v a) *
            f (Pi.single a 1) (revPow n q) := by rw [hcoeff]
      _ = _ := by ring

/-- Double right adjoint mate equals the identity on every weight-preserving linear map. -/
theorem powMate_powMate_eq_self {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) {m n : ℕ}
    (f : (g2FundPowIdx m → F) →ₗ[F] (g2FundPowIdx n → F))
    (hwt : ∀ a b, f (Pi.single a 1) b ≠ 0 → g2PowWt b = g2PowWt a) :
    powMate v (powMate v f) = f := by
  refine linMap_ext_single fun a b ↦ ?_
  rw [powMate_single, powMate_single, revPow_revPow, revPow_revPow]
  by_cases h0 : f (Pi.single a 1) b = 0
  · simp [h0]
  · have hw := hwt a b h0
    have h1 := coevPowCoeff_mul_evPowCoeff hv2 a
    have h2 := coevPowCoeff_mul_evPowCoeff hv2 (revPow n b)
    rw [g2PowWt_revPow, hw] at h2
    calc evPowCoeff v a * coevPowCoeff v (revPow n b) *
          (evPowCoeff v (revPow n b) * coevPowCoeff v a * f (Pi.single a 1) b)
        = (coevPowCoeff v a * evPowCoeff v a) *
          (coevPowCoeff v (revPow n b) * evPowCoeff v (revPow n b)) *
          f (Pi.single a 1) b := by ring
      _ = ((v : F) ^ (-2 * g2WeightForm3 (1, 1) (g2PowWt a)) *
          (v : F) ^ (-2 * g2WeightForm3 (1, 1) (-g2PowWt a))) *
          f (Pi.single a 1) b := by rw [h1, h2]
      _ = (v : F) ^ (0 : ℤ) * f (Pi.single a 1) b := by
          rw [← zpow_add₀ v.ne_zero]; congr 2
          simp only [g2WeightForm3_eq, Prod.fst_neg, Prod.snd_neg]; ring
      _ = f (Pi.single a 1) b := by simp

/-- Explicit left categorical trace of an endomorphism `f` of `P_n`. -/
def powLeftTrace (v : Fˣ) {n : ℕ} (f : Module.End F (g2FundPowIdx n → F)) : F :=
  ∑ a : g2FundPowIdx n,
    (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt a)) * f (Pi.single a 1) a

/-- Explicit right categorical trace of an endomorphism `f` of `P_n`. -/
def powRightTrace (v : Fˣ) {n : ℕ} (f : Module.End F (g2FundPowIdx n → F)) : F :=
  ∑ a : g2FundPowIdx n,
    (v : F) ^ (-2 * g2WeightForm3 (1, 1) (g2PowWt a)) * f (Pi.single a 1) a

lemma powLeftTrace_eq_ev_coev {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) {n : ℕ}
    (f : Module.End F (g2FundPowIdx n → F)) :
    evPowLin v n (kronMap LinearMap.id f (coevPowLin v n (Pi.single () 1))) () =
      powLeftTrace v f := by
  have hco : coevPowLin v n (Pi.single () 1) =
      ∑ b : g2FundPowIdx n, coevPowCoeff v b • Pi.single (b, revPow n b) (1 : F) := by
    funext ⟨b, c⟩
    simp only [coevPowLin_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single b]
    · by_cases hc : c = revPow n b <;> simp [hc]
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hco, map_sum, map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [powLeftTrace]
  refine Fintype.sum_equiv (revPow n) _ _ fun b ↦ ?_
  change coevPowCoeff v b *
      (∑ q : g2FundPowIdx n, evPowCoeff v q *
        (kronMap (LinearMap.id : Module.End F (g2FundPowIdx n → F)) f
          (Pi.single (b, revPow n b) 1) (q, revPow n q))) = _
  simp_rw [kronMap_single, LinearMap.id_apply]
  rw [Finset.sum_eq_single b
    (fun q _ hq ↦ by rw [Pi.single_eq_of_ne hq, zero_mul, mul_zero])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  rw [Pi.single_eq_same, one_mul, ← mul_assoc, coevPowCoeff_mul_evPowCoeff hv2 b, g2PowWt_revPow]
  congr 2; simp only [g2WeightForm3_eq, Prod.fst_neg, Prod.snd_neg]; ring

lemma powRightTrace_eq_ev_coev {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) {n : ℕ}
    (f : Module.End F (g2FundPowIdx n → F)) :
    evPowLin v n (kronMap f LinearMap.id (coevPowLin v n (Pi.single () 1))) () =
      powRightTrace v f := by
  have hco : coevPowLin v n (Pi.single () 1) =
      ∑ a : g2FundPowIdx n, coevPowCoeff v a • Pi.single (a, revPow n a) (1 : F) := by
    funext ⟨a, b⟩
    simp only [coevPowLin_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single a]
    · by_cases hb : b = revPow n a <;> simp [hb]
    · intro a' _ ha'; simp [Ne.symm ha']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hco, map_sum, map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [powRightTrace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change coevPowCoeff v a *
      (∑ q : g2FundPowIdx n, evPowCoeff v q *
        (kronMap f (LinearMap.id : Module.End F (g2FundPowIdx n → F))
          (Pi.single (a, revPow n a) 1) (q, revPow n q))) = _
  simp_rw [kronMap_single, LinearMap.id_apply]
  rw [Finset.sum_eq_single a
    (fun q _ hq ↦ by
      have h' : revPow n q ≠ revPow n a := fun h ↦ hq ((revPow n).injective h)
      rw [Pi.single_eq_of_ne h', mul_zero, mul_zero])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  rw [Pi.single_eq_same, mul_one, ← mul_assoc, coevPowCoeff_mul_evPowCoeff hv2 a]

/-- Explicit Drinfeld endomorphism `u_n : P_n → P_n` satisfying
`evPowLin v n ∘ (u_n ⊗ id) = evPowLin v n ∘ g2Braiding P_n P_n`. -/
noncomputable def drinfeldPow {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (n : ℕ) :
    Module.End F (g2FundPowIdx n → F) where
  toFun x c :=
    ∑ a : g2FundPowIdx n, ∑ b : g2FundPowIdx n,
      coevPowCoeff v b * evPowLin v n
        (g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n) (Pi.single (a, b) 1)) () *
        (if c = revPow n b then x a else 0)
  map_add' x y := by
    funext c
    have h (a b : g2FundPowIdx n) :
        (if c = revPow n b then (x + y) a else 0) =
          (if c = revPow n b then x a else 0) + (if c = revPow n b then y a else 0) := by
      split_ifs <;> simp
    simp_rw [h, mul_add, Finset.sum_add_distrib]; rfl
  map_smul' s x := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring

lemma drinfeldPow_single {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ)
    (a c : g2FundPowIdx n) :
    drinfeldPow hv hv2 n (Pi.single a 1) c =
      coevPowCoeff v (revPow n c) * evPowLin v n
        (g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n)
          (Pi.single (a, revPow n c) 1)) () := by
  change ∑ a' : g2FundPowIdx n, ∑ b : g2FundPowIdx n,
      coevPowCoeff v b * evPowLin v n
        (g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n) (Pi.single (a', b) 1)) () *
        (if c = revPow n b then (Pi.single a (1 : F) : g2FundPowIdx n → F) a' else 0) = _
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single (revPow n c)]
    · simp
    · intro b _ hne
      have h' : c ≠ revPow n b := fun h ↦ hne (by rw [h, revPow_revPow])
      simp [h']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs <;> simp [Pi.single_eq_of_ne ha']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Fundamental defining property of `drinfeldPow`:
`evPow(drinfeldPow(a) ⊗ b) = evPow(β(a ⊗ b))`. -/
theorem evPowLin_drinfeldPow {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ)
    (a b : g2FundPowIdx n) :
    evPowLin v n (kronMap (drinfeldPow hv hv2 n) LinearMap.id (Pi.single (a, b) 1)) () =
      evPowLin v n (g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n)
        (Pi.single (a, b) 1)) () := by
  change ∑ q : g2FundPowIdx n, evPowCoeff v q *
      (kronMap (drinfeldPow hv hv2 n) (LinearMap.id : Module.End F (g2FundPowIdx n → F))
        (Pi.single (a, b) 1) (q, revPow n q)) = _
  simp_rw [kronMap_single, LinearMap.id_apply]
  rw [Finset.sum_eq_single (revPow n b)
    (fun q _ hne ↦ by
      have h' : revPow n q ≠ b := fun h ↦ hne (by rw [← h, revPow_revPow])
      rw [Pi.single_eq_of_ne h', mul_zero, mul_zero])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  rw [revPow_revPow, Pi.single_eq_same, mul_one, drinfeldPow_single, revPow_revPow, ← mul_assoc,
    show evPowCoeff v (revPow n b) * coevPowCoeff v b = 1 by
      rw [mul_comm]; exact coevPowCoeff_mul_evPowCoeff_rev hv2 b, one_mul]

/-- Exact action of `(drinfeldPow n)ᘁ` on any singular vector `m` of weight `μ` in `P_n`:
`(drinfeldPow n)ᘁ(m) = v^{-⟨μ, μ + 2ρ⟩_3} • m`. -/
theorem powMate_drinfeldPow_singular {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (n : ℕ) {μ : ℤ × ℤ} {m : g2FundPowIdx n → F}
    (hm : IsSingularVec (g2FundPow v hv hv2 n) μ m) :
    powMate v (drinfeldPow hv hv2 n) m =
      (v : F) ^ (-g2WeightForm3 μ (μ + (2, 2))) • m := by
  let braidN : Module.End F (g2FundPowIdx n × g2FundPowIdx n → F) :=
    g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n)
  have hwt_d : ∀ a c, drinfeldPow hv hv2 n (Pi.single a 1) c ≠ 0 → g2PowWt c = g2PowWt a := by
    intro a c hne
    rw [drinfeldPow_single] at hne
    have hevne : evPowLin v n (braidN (Pi.single (a, revPow n c) 1)) () ≠ 0 :=
      right_ne_zero_of_mul hne
    have hcomp := ((evPowHom hv hv2 n).comp
      (g2BraidingHom hv (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n))).map_wt
      (a, revPow n c) () (by
        change (evPowHom hv hv2 n).toFun (braidN (Pi.single (a, revPow n c) 1)) () ≠ 0
        rw [evPowHom_toFun]; exact hevne)
    change (0, 0) = g2PowWt a + g2PowWt (revPow n c) at hcomp
    rw [g2PowWt_revPow] at hcomp
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hcomp.symm) |>.symm
  funext c
  let vec : g2FundPowIdx n × g2FundPowIdx n → F :=
    fun p ↦ (Pi.single (revPow n c) (1 : F) : g2FundPowIdx n → F) p.1 * m p.2
  have hev_eq :
      evPowLin v n (kronMap LinearMap.id (powMate v (drinfeldPow hv hv2 n)) vec) () =
      evPowLin v n (braidN vec) () := by
    have hm_exp : vec = ∑ q : g2FundPowIdx n, m q • Pi.single (revPow n c, q) (1 : F) := by
      funext ⟨a, b⟩
      simp only [vec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single b]
      · by_cases ha : a = revPow n c <;> simp [ha]
      · intro q _ hqb; simp [Ne.symm hqb]
      · intro hm0; exact (hm0 (Finset.mem_univ _)).elim
    rw [hm_exp, map_sum, map_sum, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [← evPowLin_powMate hv2 (drinfeldPow hv hv2 n) hwt_d (revPow n c) q]
    exact congrArg (fun x ↦ m q * x) (evPowLin_drinfeldPow hv hv2 n (revPow n c) q)
  have hLHS :
      evPowLin v n (kronMap LinearMap.id (powMate v (drinfeldPow hv hv2 n)) vec) () =
      evPowCoeff v (revPow n c) * powMate v (drinfeldPow hv hv2 n) m c := by
    change ∑ q : g2FundPowIdx n, evPowCoeff v q *
      (kronMap LinearMap.id (powMate v (drinfeldPow hv hv2 n)) vec) (q, revPow n q) = _
    simp_rw [vec, kronMap_apply_mul, LinearMap.id_apply]
    rw [Finset.sum_eq_single (revPow n c)
      (fun q _ hq ↦ by rw [Pi.single_eq_of_ne hq, zero_mul, mul_zero])
      (fun hm0 ↦ (hm0 (Finset.mem_univ _)).elim)]
    rw [Pi.single_eq_same, one_mul, revPow_revPow]
  have hwt_c : IsWeightVec (g2FundPow v hv hv2 n) (g2PowWt (revPow n c))
      (Pi.single (revPow n c) (1 : F)) := fun d hd ↦ by
    have hdc : d = revPow n c := by by_contra hne; exact hd (Pi.single_eq_of_ne hne 1)
    subst hdc; exact g2FundPow_wt hv hv2 n _
  have hRHS :
      evPowLin v n (braidN vec) () =
      evPowCoeff v (revPow n c) * ((v : F) ^ (-g2WeightForm3 μ (μ + (2, 2))) * m c) := by
    have hbr : braidN vec =
        (v : F) ^ g2WeightForm3 (g2PowWt (revPow n c)) μ •
          (fun p : g2FundPowIdx n × g2FundPowIdx n ↦
            m p.1 * (Pi.single (revPow n c) (1 : F) : g2FundPowIdx n → F) p.2) :=
      g2Braiding_apply_singular_right hwt_c hm
    rw [hbr, map_smul, Pi.smul_apply, smul_eq_mul]
    change (v : F) ^ g2WeightForm3 (g2PowWt (revPow n c)) μ *
      (∑ q : g2FundPowIdx n, evPowCoeff v q *
        (m q * (Pi.single (revPow n c) (1 : F) : g2FundPowIdx n → F) (revPow n q))) = _
    rw [Finset.sum_eq_single c
      (fun q _ hq ↦ by
        have h' : revPow n q ≠ revPow n c := fun h ↦ hq ((revPow n).injective h)
        rw [Pi.single_eq_of_ne h', mul_zero, mul_zero])
      (fun hm0 ↦ (hm0 (Finset.mem_univ _)).elim)]
    rw [Pi.single_eq_same, mul_one]
    by_cases hmc : m c = 0
    · simp [hmc]
    · have hμ : g2PowWt c = μ := by
        have h := hm.1 c hmc; rwa [g2FundPow_wt] at h
      rw [evPowCoeff_rev v c, g2PowWt_revPow, hμ]
      have hexp : g2WeightForm3 (-μ) μ =
          2 * g2WeightForm3 (1, 1) μ + -g2WeightForm3 μ (μ + (2, 2)) := by
        simp only [g2WeightForm3_eq, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add]; ring
      rw [hexp, zpow_add₀ v.ne_zero]; ring
  rw [hLHS, hRHS] at hev_eq
  have hev_ne : evPowCoeff v (revPow n c) ≠ 0 := by
    intro h0
    have h1 := coevPowCoeff_mul_evPowCoeff_rev hv2 c
    rw [h0, mul_zero] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hev_ne hev_eq

end NestedDuality

/-! ### 2. Diagonal Contravariant Form $h^{\otimes n}$ -/

section ContravariantForm

variable {F : Type*} [Field F]

/-- Diagonal contravariant form weights on $V(\omega_1)$: `(1, 1, 1, 1 + v⁻², 1, 1, 1)`. -/
def g2FundFormWt (v : Fˣ) (a : Fin 7) : F :=
  if a.1 = 3 then 1 + (v : F) ^ (-2 : ℤ) else 1

/-- Tensor-product diagonal contravariant form weights $h^{\otimes n}$ on `g2FundPowIdx n`. -/
def g2PowFormWt (v : Fˣ) : ∀ {n : ℕ}, g2FundPowIdx n → F
  | 0, _ => 1
  | _ + 1, (p, a) => g2PowFormWt v p * g2FundFormWt v a

lemma g2PowFormWt_eq_prod (v : Fˣ) {n : ℕ} (p : g2FundPowIdx n) :
    g2PowFormWt v p = ∏ i : Fin n, g2FundFormWt v (g2ToVec p i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨p, a⟩
    rw [Fin.prod_univ_castSucc]
    simp only [g2PowFormWt, g2ToVec_succ, Fin.snoc_castSucc, Fin.snoc_last, ih p]

private lemma g2FundFormWt_actE_adj (v : Fˣ) (i : Fin 2) (a b : Fin 7) :
    g2FundFormWt v a * g2FundActE v i (Pi.single b 1) a =
      g2FundFormWt v b * (v : F) ^ (-(g2Deg i : ℤ)) *
        g2FundActF v i (Pi.single a 1) b *
        (v : F) ^ g2WeightForm3 (g2FundWt a) (g2SimpleRoot i) := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases i
  · fin_cases a <;> fin_cases b <;>
      simp only [g2FundFormWt, g2FundActE_single_vec, g2FundActF_single_vec, g2FundWt_def,
        g2Q2_def, g2WeightForm3_eq, Pi.single_apply,
        Pi.smul_apply, smul_eq_mul, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod] <;>
      norm_num <;> field_simp
  · fin_cases a <;> fin_cases b <;>
      simp only [g2FundFormWt, g2FundActE_single_vec, g2FundActF_single_vec, g2FundWt_def,
        g2WeightForm3_eq, Pi.single_apply,
        Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod] <;>
      norm_num

/-- Entrywise contravariant adjointness of `actE i` on `g2FundPow v hv hv2 n`. -/
theorem g2PowFormWt_actE_adj {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (i : Fin 2) : ∀ (n : ℕ) (a b : g2FundPowIdx n),
    g2PowFormWt v a * (g2FundPow v hv hv2 n).actE i (Pi.single b 1) a =
      g2PowFormWt v b * (v : F) ^ (-(g2Deg i : ℤ)) *
        (g2FundPow v hv hv2 n).actF i (Pi.single a 1) b *
        (v : F) ^ g2WeightForm3 (g2PowWt a) (g2SimpleRoot i)
  | 0, (), () => by change 1 * 0 = 1 * _ * 0 * _; ring
  | n + 1, (a₁, a₂), (b₁, b₂) => by
    let Pn := g2FundPow v hv hv2 n
    let idV : Module.End F (Fin 7 → F) := LinearMap.id
    let idP : Module.End F (g2FundPowIdx n → F) := LinearMap.id
    let opKP : Module.End F (g2FundPowIdx n → F) :=
      diagEnd fun p ↦ (v : F) ^ g2WeightForm3 (g2PowWt p) (g2RootVec (g2UnitDeg i))
    let opKInvV : Module.End F (Fin 7 → F) :=
      diagEnd fun a ↦ (v : F) ^ (-g2WeightForm3 (g2FundWt a) (g2RootVec (g2UnitDeg i)))
    have hE : (g2FundPow v hv hv2 (n + 1)).actE i (Pi.single (b₁, b₂) 1) (a₁, a₂) =
        Pn.actE i (Pi.single b₁ 1) a₁ * (Pi.single b₂ (1 : F) : Fin 7 → F) a₂ +
        (v : F) ^ g2WeightForm3 (g2PowWt a₁) (g2SimpleRoot i) *
          (Pi.single b₁ (1 : F) : g2FundPowIdx n → F) a₁ *
          g2FundActE v i (Pi.single b₂ 1) a₂ := by
      change (kronMap (g2PowActE v n i) idV + kronMap opKP (g2FundActE v i))
        (Pi.single (b₁, b₂) 1) (a₁, a₂) = _
      rw [LinearMap.add_apply, Pi.add_apply, kronMap_single, kronMap_single, LinearMap.id_apply]
      change g2PowActE v n i (Pi.single b₁ 1) a₁ * _ +
        ((v : F) ^ g2WeightForm3 (g2PowWt a₁) (g2RootVec (g2UnitDeg i)) * _) * _ = _
      rw [g2RootVec_unitDeg]; rfl
    have hF : (g2FundPow v hv hv2 (n + 1)).actF i (Pi.single (a₁, a₂) 1) (b₁, b₂) =
        Pn.actF i (Pi.single a₁ 1) b₁ *
          ((v : F) ^ (-g2WeightForm3 (g2FundWt b₂) (g2SimpleRoot i)) *
            (Pi.single a₂ (1 : F) : Fin 7 → F) b₂) +
        (Pi.single a₁ (1 : F) : g2FundPowIdx n → F) b₁ *
          g2FundActF v i (Pi.single a₂ 1) b₂ := by
      change (kronMap (g2PowActF v n i) opKInvV + kronMap idP (g2FundActF v i))
        (Pi.single (a₁, a₂) 1) (b₁, b₂) = _
      rw [LinearMap.add_apply, Pi.add_apply, kronMap_single, kronMap_single, LinearMap.id_apply]
      change g2PowActF v n i (Pi.single a₁ 1) b₁ *
        ((v : F) ^ (-g2WeightForm3 (g2FundWt b₂) (g2RootVec (g2UnitDeg i))) * _) + _ = _
      rw [g2RootVec_unitDeg]; rfl
    rw [hE, hF]
    simp only [g2PowFormWt, g2PowWt_succ]
    have hwtAdd : (v : F) ^ g2WeightForm3 (g2PowWt a₁ + g2FundWt a₂) (g2SimpleRoot i) =
        (v : F) ^ g2WeightForm3 (g2PowWt a₁) (g2SimpleRoot i) *
          (v : F) ^ g2WeightForm3 (g2FundWt a₂) (g2SimpleRoot i) := by
      rw [← zpow_add₀ v.ne_zero]; congr 1
      simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
    rw [hwtAdd]
    have ht1 : g2PowFormWt v a₁ * g2FundFormWt v a₂ *
        (Pn.actE i (Pi.single b₁ 1) a₁ * (Pi.single b₂ (1 : F) : Fin 7 → F) a₂) =
        g2PowFormWt v b₁ * g2FundFormWt v b₂ * (v : F) ^ (-(g2Deg i : ℤ)) *
          (Pn.actF i (Pi.single a₁ 1) b₁ *
            ((v : F) ^ (-g2WeightForm3 (g2FundWt b₂) (g2SimpleRoot i)) *
              (Pi.single a₂ (1 : F) : Fin 7 → F) b₂)) *
          ((v : F) ^ g2WeightForm3 (g2PowWt a₁) (g2SimpleRoot i) *
            (v : F) ^ g2WeightForm3 (g2FundWt a₂) (g2SimpleRoot i)) := by
      by_cases h2 : a₂ = b₂
      · subst h2
        simp only [Pi.single_eq_same, mul_one]
        have hih := g2PowFormWt_actE_adj hv hv2 i n a₁ b₁
        have hcan : (v : F) ^ (-g2WeightForm3 (g2FundWt a₂) (g2SimpleRoot i)) *
            (v : F) ^ g2WeightForm3 (g2FundWt a₂) (g2SimpleRoot i) = 1 := by
          rw [← zpow_add₀ v.ne_zero, neg_add_cancel, zpow_zero]
        linear_combination g2FundFormWt v a₂ * hih +
          (-(g2PowFormWt v b₁ * g2FundFormWt v a₂ * (v : F) ^ (-(g2Deg i : ℤ)) *
            Pn.actF i (Pi.single a₁ 1) b₁ *
            (v : F) ^ g2WeightForm3 (g2PowWt a₁) (g2SimpleRoot i))) * hcan
      · simp [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne (Ne.symm h2)]
    have ht2 : g2PowFormWt v a₁ * g2FundFormWt v a₂ *
        ((v : F) ^ g2WeightForm3 (g2PowWt a₁) (g2SimpleRoot i) *
          (Pi.single b₁ (1 : F) : g2FundPowIdx n → F) a₁ *
          g2FundActE v i (Pi.single b₂ 1) a₂) =
        g2PowFormWt v b₁ * g2FundFormWt v b₂ * (v : F) ^ (-(g2Deg i : ℤ)) *
          ((Pi.single a₁ (1 : F) : g2FundPowIdx n → F) b₁ *
            g2FundActF v i (Pi.single a₂ 1) b₂) *
          ((v : F) ^ g2WeightForm3 (g2PowWt a₁) (g2SimpleRoot i) *
            (v : F) ^ g2WeightForm3 (g2FundWt a₂) (g2SimpleRoot i)) := by
      by_cases h1 : a₁ = b₁
      · subst h1
        simp only [Pi.single_eq_same, mul_one, one_mul]
        linear_combination g2PowFormWt v a₁ *
          (v : F) ^ g2WeightForm3 (g2PowWt a₁) (g2SimpleRoot i) *
          g2FundFormWt_actE_adj v i a₂ b₂
      · simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne (Ne.symm h1)]
    linear_combination ht1 + ht2

/-- Entrywise contravariant adjointness of `actF i` on `g2FundPow v hv hv2 n`. -/
theorem g2PowFormWt_actF_adj {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (i : Fin 2) (n : ℕ) (a b : g2FundPowIdx n) :
    g2PowFormWt v a * (g2FundPow v hv hv2 n).actF i (Pi.single b 1) a =
      g2PowFormWt v b * (v : F) ^ (g2Deg i : ℤ) *
        (v : F) ^ (-g2WeightForm3 (g2PowWt b) (g2SimpleRoot i)) *
        (g2FundPow v hv hv2 n).actE i (Pi.single a 1) b := by
  have h := g2PowFormWt_actE_adj hv hv2 i n b a
  have hdeg : (v : F) ^ (g2Deg i : ℤ) * (v : F) ^ (-(g2Deg i : ℤ)) = 1 := by
    rw [← zpow_add₀ v.ne_zero, add_neg_cancel, zpow_zero]
  have hwt : (v : F) ^ (-g2WeightForm3 (g2PowWt b) (g2SimpleRoot i)) *
      (v : F) ^ g2WeightForm3 (g2PowWt b) (g2SimpleRoot i) = 1 := by
    rw [← zpow_add₀ v.ne_zero, neg_add_cancel, zpow_zero]
  calc g2PowFormWt v a * (g2FundPow v hv hv2 n).actF i (Pi.single b 1) a
      = (g2PowFormWt v a * (v : F) ^ (-(g2Deg i : ℤ)) *
          (g2FundPow v hv hv2 n).actF i (Pi.single b 1) a *
          (v : F) ^ g2WeightForm3 (g2PowWt b) (g2SimpleRoot i)) *
        ((v : F) ^ (g2Deg i : ℤ) *
          (v : F) ^ (-g2WeightForm3 (g2PowWt b) (g2SimpleRoot i))) := by
        linear_combination
          -(g2PowFormWt v a * (g2FundPow v hv hv2 n).actF i (Pi.single b 1) a *
            (v : F) ^ (-g2WeightForm3 (g2PowWt b) (g2SimpleRoot i)) *
            (v : F) ^ g2WeightForm3 (g2PowWt b) (g2SimpleRoot i)) * hdeg -
          (g2PowFormWt v a * (g2FundPow v hv hv2 n).actF i (Pi.single b 1) a) * hwt
    _ = (g2PowFormWt v b * (g2FundPow v hv hv2 n).actE i (Pi.single a 1) b) *
        ((v : F) ^ (g2Deg i : ℤ) *
          (v : F) ^ (-g2WeightForm3 (g2PowWt b) (g2SimpleRoot i))) := by rw [← h]
    _ = _ := by ring

end ContravariantForm


end G2Quantum

end CategoryTheory
