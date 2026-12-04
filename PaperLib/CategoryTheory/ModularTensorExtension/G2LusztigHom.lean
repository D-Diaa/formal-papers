module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2LusztigRel

import Mathlib.Tactic.Ring

/-!
# Lusztig-Form Module Homomorphisms on Tensor Powers of $V(\omega_1)$

This module defines Lusztig-form module homomorphisms `G2LusModHom v m n` between tensor powers
$P_m \to P_n$ over any field $F$ and unit $v \in F^\times$, establishes their $F$-vector space
structure, composition, base change `mapMat`, cast morphisms `castHom`, and tensor product `tensor`
via `divPowE_split` and `divPowF_split`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section LusztigHom

open scoped LaurentPolynomial

variable {F : Type*} [Field F]

/-- A morphism $P_m \to P_n$ over $(F, v)$ preserving weight spaces and intertwining all Lusztig
divided powers $E_i^{(r)}, F_i^{(r)}$. -/
@[ext]
structure G2LusModHom (v : Fˣ) (m n : ℕ) where
  /-- Underlying $F$-linear map `(g2FundPowIdx m → F) →ₗ[F] (g2FundPowIdx n → F)`. -/
  toFun : (g2FundPowIdx m → F) →ₗ[F] (g2FundPowIdx n → F)
  /-- Preservation of weight spaces on basis vectors. -/
  map_wt : ∀ (a : g2FundPowIdx m) (b : g2FundPowIdx n),
    toFun (Pi.single a 1) b ≠ 0 → g2PowWt b = g2PowWt a
  /-- Intertwining of all divided raising powers $E_i^{(r)}$. -/
  map_divPowE : ∀ (i : Fin 2) (r : ℕ),
    toFun ∘ₗ divPowE v m i r = divPowE v n i r ∘ₗ toFun
  /-- Intertwining of all divided lowering powers $F_i^{(r)}$. -/
  map_divPowF : ∀ (i : Fin 2) (r : ℕ),
    toFun ∘ₗ divPowF v m i r = divPowF v n i r ∘ₗ toFun

namespace G2LusModHom

/-- Identity Lusztig morphism on $P_n$. -/
def id (v : Fˣ) (n : ℕ) : G2LusModHom v n n where
  toFun := LinearMap.id
  map_wt a b h := by
    by_cases hab : b = a
    · subst hab; rfl
    · exact (h (Pi.single_eq_of_ne hab 1)).elim
  map_divPowE _ _ := by rw [LinearMap.id_comp, LinearMap.comp_id]
  map_divPowF _ _ := by rw [LinearMap.id_comp, LinearMap.comp_id]

@[simp] lemma id_toFun (v : Fˣ) (n : ℕ) : (id v n).toFun = LinearMap.id := rfl

/-- Composition of Lusztig morphisms. -/
def comp {v : Fˣ} {m n k : ℕ} (g : G2LusModHom v n k) (f : G2LusModHom v m n) :
    G2LusModHom v m k where
  toFun := g.toFun ∘ₗ f.toFun
  map_wt a c h := by
    have hexp : f.toFun (Pi.single a 1) =
        ∑ b : g2FundPowIdx n, f.toFun (Pi.single a 1) b • Pi.single b 1 := by
      funext b; simp [Pi.single_apply]
    rw [LinearMap.comp_apply, hexp, map_sum, Finset.sum_apply] at h
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hb
    exact (g.map_wt b c (right_ne_zero_of_mul hb)).trans (f.map_wt a b (left_ne_zero_of_mul hb))
  map_divPowE i r := by
    rw [LinearMap.comp_assoc, f.map_divPowE i r, ← LinearMap.comp_assoc, g.map_divPowE i r,
      LinearMap.comp_assoc]
  map_divPowF i r := by
    rw [LinearMap.comp_assoc, f.map_divPowF i r, ← LinearMap.comp_assoc, g.map_divPowF i r,
      LinearMap.comp_assoc]

@[simp] lemma comp_toFun {v : Fˣ} {m n k : ℕ} (g : G2LusModHom v n k) (f : G2LusModHom v m n) :
    (g.comp f).toFun = g.toFun ∘ₗ f.toFun := rfl

@[simp] lemma id_comp {v : Fˣ} {m n : ℕ} (f : G2LusModHom v m n) : (id v n).comp f = f :=
  G2LusModHom.ext (LinearMap.id_comp f.toFun)

@[simp] lemma comp_id {v : Fˣ} {m n : ℕ} (f : G2LusModHom v m n) : f.comp (id v m) = f :=
  G2LusModHom.ext (LinearMap.comp_id f.toFun)

@[simp] lemma comp_assoc {v : Fˣ} {m n k l : ℕ}
    (h : G2LusModHom v k l) (g : G2LusModHom v n k) (f : G2LusModHom v m n) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  G2LusModHom.ext (LinearMap.comp_assoc f.toFun g.toFun h.toFun)

instance instG2U2 (v : Fˣ) (m n : ℕ) : Zero (G2LusModHom v m n) where
  zero :=
    { toFun := 0
      map_wt _ _ h := (h rfl).elim
      map_divPowE _ _ := by simp
      map_divPowF _ _ := by simp }

instance instG2U3 (v : Fˣ) (m n : ℕ) : Add (G2LusModHom v m n) where
  add f g :=
    { toFun := f.toFun + g.toFun
      map_wt a b h := by
        rw [LinearMap.add_apply, Pi.add_apply] at h
        by_cases hf : f.toFun (Pi.single a 1) b = 0
        · rw [hf, zero_add] at h; exact g.map_wt a b h
        · exact f.map_wt a b hf
      map_divPowE i r := by
        rw [LinearMap.add_comp, LinearMap.comp_add, f.map_divPowE, g.map_divPowE]
      map_divPowF i r := by
        rw [LinearMap.add_comp, LinearMap.comp_add, f.map_divPowF, g.map_divPowF] }

instance instG2U4 (v : Fˣ) (m n : ℕ) : Neg (G2LusModHom v m n) where
  neg f :=
    { toFun := -f.toFun
      map_wt a b h := f.map_wt a b (neg_ne_zero.mp h)
      map_divPowE i r := by rw [LinearMap.neg_comp, LinearMap.comp_neg, f.map_divPowE]
      map_divPowF i r := by rw [LinearMap.neg_comp, LinearMap.comp_neg, f.map_divPowF] }

instance instG2U5 (v : Fˣ) (m n : ℕ) : Sub (G2LusModHom v m n) where
  sub f g :=
    { toFun := f.toFun - g.toFun
      map_wt a b h := by
        rw [LinearMap.sub_apply, Pi.sub_apply] at h
        by_cases hf : f.toFun (Pi.single a 1) b = 0
        · rw [hf, zero_sub] at h; exact g.map_wt a b (neg_ne_zero.mp h)
        · exact f.map_wt a b hf
      map_divPowE i r := by
        rw [LinearMap.sub_comp, LinearMap.comp_sub, f.map_divPowE, g.map_divPowE]
      map_divPowF i r := by
        rw [LinearMap.sub_comp, LinearMap.comp_sub, f.map_divPowF, g.map_divPowF] }

instance instG2U6 (v : Fˣ) (m n : ℕ) : SMul F (G2LusModHom v m n) where
  smul c f :=
    { toFun := c • f.toFun
      map_wt a b h := by
        rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h
        exact f.map_wt a b (right_ne_zero_of_mul h)
      map_divPowE i r := by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_divPowE]
      map_divPowF i r := by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_divPowF] }

@[simp] lemma zero_toFun (v : Fˣ) (m n : ℕ) : (0 : G2LusModHom v m n).toFun = 0 := rfl

@[simp] lemma add_toFun {v : Fˣ} {m n : ℕ} (f g : G2LusModHom v m n) :
    (f + g).toFun = f.toFun + g.toFun := rfl

@[simp] lemma neg_toFun {v : Fˣ} {m n : ℕ} (f : G2LusModHom v m n) :
    (-f).toFun = -f.toFun := rfl

@[simp] lemma sub_toFun {v : Fˣ} {m n : ℕ} (f g : G2LusModHom v m n) :
    (f - g).toFun = f.toFun - g.toFun := rfl

@[simp] lemma smul_toFun {v : Fˣ} {m n : ℕ} (c : F) (f : G2LusModHom v m n) :
    (c • f).toFun = c • f.toFun := rfl

instance instG2U7 (v : Fˣ) (m n : ℕ) : AddCommGroup (G2LusModHom v m n) where
  add_assoc f g h := G2LusModHom.ext (add_assoc f.toFun g.toFun h.toFun)
  zero_add f := G2LusModHom.ext (zero_add f.toFun)
  add_zero f := G2LusModHom.ext (add_zero f.toFun)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := G2LusModHom.ext (neg_add_cancel f.toFun)
  add_comm f g := G2LusModHom.ext (add_comm f.toFun g.toFun)
  sub_eq_add_neg f g := G2LusModHom.ext (sub_eq_add_neg f.toFun g.toFun)

instance instG2U8 (v : Fˣ) (m n : ℕ) : Module F (G2LusModHom v m n) where
  one_smul f := G2LusModHom.ext (one_smul F f.toFun)
  mul_smul c d f := G2LusModHom.ext (mul_smul c d f.toFun)
  smul_zero c := G2LusModHom.ext (smul_zero c)
  smul_add c f g := G2LusModHom.ext (smul_add c f.toFun g.toFun)
  add_smul c d f := G2LusModHom.ext (add_smul c d f.toFun)
  zero_smul f := G2LusModHom.ext (zero_smul F f.toFun)

lemma map_wtProj {v : Fˣ} {m n : ℕ} (f : G2LusModHom v m n) (μ : ℤ × ℤ) :
    f.toFun ∘ₗ g2WtProj m μ = g2WtProj n μ ∘ₗ f.toFun := by
  refine linMap_ext_single fun a b ↦ ?_
  have h1 : g2WtProj m μ (Pi.single a (1 : F)) =
      if g2PowWt a = μ then Pi.single a 1 else 0 := by
    funext c
    by_cases hca : c = a
    · subst hca; split_ifs with hμ <;> simp [hμ]
    · split_ifs <;> simp [Pi.single_eq_of_ne hca]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, g2WtProj_apply]
  by_cases hf : f.toFun (Pi.single a 1) b = 0
  · split_ifs <;> simp [hf]
  · rw [f.map_wt a b hf]
    split_ifs <;> simp

lemma map_powOpK {v : Fˣ} {m n : ℕ} (f : G2LusModHom v m n) (i : Fin 2) :
    f.toFun ∘ₗ powOpK v m i = powOpK v n i ∘ₗ f.toFun := by
  refine linMap_ext_single fun a b ↦ ?_
  have h1 : powOpK v m i (Pi.single a (1 : F)) =
      ((qUnit v i : F) ^ g2WtCoord i (g2PowWt a)) • Pi.single a 1 := by
    funext c
    have hpow := powOpK_pow_apply v m i 1 (Pi.single a (1 : F)) c
    rw [pow_one, Nat.cast_one, one_mul] at hpow
    rw [hpow, Pi.smul_apply, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; rfl
    · simp [Pi.single_eq_of_ne hca]
  have h2 : powOpK v n i (f.toFun (Pi.single a 1)) b =
      (qUnit v i : F) ^ g2WtCoord i (g2PowWt b) * f.toFun (Pi.single a 1) b := by
    have hpow := powOpK_pow_apply v n i 1 (f.toFun (Pi.single a 1)) b
    rw [pow_one, Nat.cast_one, one_mul] at hpow
    exact hpow
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h2, map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hf : f.toFun (Pi.single a 1) b = 0
  · simp [hf]
  · rw [f.map_wt a b hf]

lemma map_powOpKInv {v : Fˣ} {m n : ℕ} (f : G2LusModHom v m n) (i : Fin 2) :
    f.toFun ∘ₗ powOpKInv v m i = powOpKInv v n i ∘ₗ f.toFun := by
  refine linMap_ext_single fun a b ↦ ?_
  have h1 : powOpKInv v m i (Pi.single a (1 : F)) =
      ((qUnit v i : F) ^ (-g2WtCoord i (g2PowWt a))) • Pi.single a 1 := by
    funext c
    have hpow := powOpKInv_pow_apply v m i 1 (Pi.single a (1 : F)) c
    rw [pow_one, Nat.cast_one, neg_mul, one_mul] at hpow
    rw [hpow, Pi.smul_apply, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; rfl
    · simp [Pi.single_eq_of_ne hca]
  have h2 : powOpKInv v n i (f.toFun (Pi.single a 1)) b =
      (qUnit v i : F) ^ (-g2WtCoord i (g2PowWt b)) * f.toFun (Pi.single a 1) b := by
    have hpow := powOpKInv_pow_apply v n i 1 (f.toFun (Pi.single a 1)) b
    rw [pow_one, Nat.cast_one, neg_mul, one_mul] at hpow
    exact hpow
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h2, map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hf : f.toFun (Pi.single a 1) b = 0
  · simp [hf]
  · rw [f.map_wt a b hf]

/-- Forget divided powers of order $\ge 2$, obtaining a `G2ModHom`. -/
def toG2ModHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) {m n : ℕ}
    (f : G2LusModHom v m n) :
    G2ModHom (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) where
  toFun := f.toFun
  map_wt a b h := f.map_wt a b h
  map_E i := by
    have h := f.map_divPowE i 1
    rw [divPowE_one, divPowE_one] at h
    exact h
  map_F i := by
    have h := f.map_divPowF i 1
    rw [divPowF_one, divPowF_one] at h
    exact h

@[simp] lemma toG2ModHom_toFun {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {m n : ℕ} (f : G2LusModHom v m n) : (f.toG2ModHom hv hv2).toFun = f.toFun := rfl

/-- Over the generic function field `RatFunc ℂ`, every `G2ModHom` between tensor powers
automatically intertwines all Lusztig divided powers. -/
def ofRatModHom {m n : ℕ}
    (f : G2ModHom
      (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero m)
      (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)) :
    G2LusModHom g2RatParam m n where
  toFun := f.toFun
  map_wt a b h := f.map_wt a b h
  map_divPowE i r := by
    let fL : (g2FundPowIdx m → RatFunc ℂ) →ₗ[RatFunc ℂ] (g2FundPowIdx n → RatFunc ℂ) := f.toFun
    change fL ∘ₗ divPowE g2RatParam m i r = divPowE g2RatParam n i r ∘ₗ fL
    refine smul_right_injective _ (laurentEval_qUnit_factorial_ne_zero i r) ?_
    dsimp only
    rw [← LinearMap.comp_smul, ← LinearMap.smul_comp,
      laurentFactorial_smul_divPowE g2RatParam i m r,
      laurentFactorial_smul_divPowE g2RatParam i n r]
    have hE : fL ∘ₗ g2PowActE g2RatParam m i = g2PowActE g2RatParam n i ∘ₗ fL := f.map_E i
    induction r with
    | zero => simp [Module.End.one_eq_id]
    | succ r ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, hE, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
  map_divPowF i r := by
    let fL : (g2FundPowIdx m → RatFunc ℂ) →ₗ[RatFunc ℂ] (g2FundPowIdx n → RatFunc ℂ) := f.toFun
    change fL ∘ₗ divPowF g2RatParam m i r = divPowF g2RatParam n i r ∘ₗ fL
    refine smul_right_injective _ (laurentEval_qUnit_factorial_ne_zero i r) ?_
    dsimp only
    rw [← LinearMap.comp_smul, ← LinearMap.smul_comp,
      laurentFactorial_smul_divPowF g2RatParam i m r,
      laurentFactorial_smul_divPowF g2RatParam i n r]
    have hF : fL ∘ₗ g2PowActF g2RatParam m i = g2PowActF g2RatParam n i ∘ₗ fL := f.map_F i
    induction r with
    | zero => simp [Module.End.one_eq_id]
    | succ r ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, hF, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

@[simp] lemma ofRatModHom_toFun {m n : ℕ}
    (f : G2ModHom
      (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero m)
      (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)) :
    (ofRatModHom f).toFun = f.toFun := rfl

/-- Base-change of a `G2LusModHom` along a ring homomorphism `φ : R →+* F'` sending `v ↦ v'`. -/
def mapMat {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφv : φ ⟨(v : F), hv⟩ = (v' : F')) {m n : ℕ}
    (f : G2LusModHom v m n) (hf : HasMatEntries R f.toFun) :
    G2LusModHom v' m n where
  toFun := G2Quantum.mapMat φ f.toFun hf
  map_wt a b h := by
    rw [mapMat_single] at h
    apply f.map_wt a b
    intro h0
    apply h
    have hzero : (⟨f.toFun (Pi.single a 1) b, hf a b⟩ : R) = 0 := Subtype.ext h0
    rw [hzero, map_zero]
  map_divPowE i r := by
    have hEm : HasMatEntries R (divPowE v m i r) :=
      (divPowE_laurent v i m r).of_le (laurentSubring_le_of_mem hv hvi)
    have hEn : HasMatEntries R (divPowE v n i r) :=
      (divPowE_laurent v i n r).of_le (laurentSubring_le_of_mem hv hvi)
    rw [← mapMat_divPowE φ hv hvi hφv i m r hEm, ← mapMat_divPowE φ hv hvi hφv i n r hEn,
      ← mapMat_comp φ hf hEm, ← mapMat_comp φ hEn hf]
    exact mapMat_congr φ (hf.comp hEm) (hEn.comp hf) (f.map_divPowE i r)
  map_divPowF i r := by
    have hFm : HasMatEntries R (divPowF v m i r) :=
      (divPowF_laurent v i m r).of_le (laurentSubring_le_of_mem hv hvi)
    have hFn : HasMatEntries R (divPowF v n i r) :=
      (divPowF_laurent v i n r).of_le (laurentSubring_le_of_mem hv hvi)
    rw [← mapMat_divPowF φ hv hvi hφv i m r hFm, ← mapMat_divPowF φ hv hvi hφv i n r hFn,
      ← mapMat_comp φ hf hFm, ← mapMat_comp φ hFn hf]
    exact mapMat_congr φ (hf.comp hFm) (hFn.comp hf) (f.map_divPowF i r)

@[simp] lemma mapMat_toFun {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφv : φ ⟨(v : F), hv⟩ = (v' : F')) {m n : ℕ}
    (f : G2LusModHom v m n) (hf : HasMatEntries R f.toFun) :
    (f.mapMat φ hv hvi hφv hf).toFun = G2Quantum.mapMat φ f.toFun hf := rfl

lemma g2PowWt_splitEquiv {m n : ℕ} (p : g2FundPowIdx (m + n)) :
    g2PowWt p = g2PowWt (g2SplitEquiv m n p).1 + g2PowWt (g2SplitEquiv m n p).2 := by
  induction n with
  | zero => exact (add_zero (g2PowWt p)).symm
  | succ n ih =>
    rcases p with ⟨q, a⟩
    have hL : g2SplitEquiv m (n + 1) (q, a) =
        ((g2SplitEquiv m n q).1, ((g2SplitEquiv m n q).2, a)) := rfl
    rw [hL, g2PowWt_succ, g2PowWt_succ, ih q, add_assoc]

private lemma permLin_castIdx_refl (m : ℕ) :
    permLin (F := F) (g2CastIdx (rfl : m = m)) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ funext fun q ↦ ?_
  rw [permLin_apply, LinearMap.id_apply]
  rfl

/-- Cast isomorphism `P_m → P_n` along `m = n` as a `G2LusModHom`. -/
def castHom (v : Fˣ) {m n : ℕ} (h : m = n) : G2LusModHom v m n where
  toFun := permLin (g2CastIdx h)
  map_wt a b hab := by
    subst h
    rw [permLin_castIdx_refl, LinearMap.id_apply] at hab
    by_cases hba : b = a
    · subst hba; rfl
    · exact (hab (Pi.single_eq_of_ne hba 1)).elim
  map_divPowE i r := by
    subst h
    rw [permLin_castIdx_refl, LinearMap.id_comp, LinearMap.comp_id]
  map_divPowF i r := by
    subst h
    rw [permLin_castIdx_refl, LinearMap.id_comp, LinearMap.comp_id]

@[simp] lemma castHom_toFun (v : Fˣ) {m n : ℕ} (h : m = n) :
    (castHom v h).toFun = permLin (g2CastIdx h) := rfl

private lemma comp_finset_sum_left {α β γ ι : Type*} (L : (β → F) →ₗ[F] (γ → F))
    (s : Finset ι) (g : ι → (α → F) →ₗ[F] (β → F)) :
    L ∘ₗ (∑ j ∈ s, g j) = ∑ j ∈ s, (L ∘ₗ g j) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

private lemma comp_finset_sum_right {α β γ ι : Type*} (s : Finset ι)
    (g : ι → (β → F) →ₗ[F] (γ → F)) (L : (α → F) →ₗ[F] (β → F)) :
    (∑ j ∈ s, g j) ∘ₗ L = ∑ j ∈ s, (g j ∘ₗ L) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]

/-- Tensor product of Lusztig morphisms $f \otimes g : P_{m_1 + m_2} \to P_{n_1 + n_2}$. -/
def tensor {v : Fˣ} {m₁ n₁ m₂ n₂ : ℕ}
    (f : G2LusModHom v m₁ n₁) (g : G2LusModHom v m₂ n₂) :
    G2LusModHom v (m₁ + m₂) (n₁ + n₂) where
  toFun := permLin (g2SplitEquiv n₁ n₂).symm ∘ₗ kronMap f.toFun g.toFun ∘ₗ
    permLin (g2SplitEquiv m₁ m₂)
  map_wt a b h := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, permLin_single, permLin_apply,
      kronMap_single] at h
    have hf := f.map_wt (g2SplitEquiv m₁ m₂ a).1 (g2SplitEquiv n₁ n₂ b).1 (left_ne_zero_of_mul h)
    have hg := g.map_wt (g2SplitEquiv m₁ m₂ a).2 (g2SplitEquiv n₁ n₂ b).2 (right_ne_zero_of_mul h)
    rw [g2PowWt_splitEquiv b, g2PowWt_splitEquiv a, hf, hg]
  map_divPowE i r := by
    have hKpow : ∀ s : ℕ, f.toFun ∘ₗ (powOpK v m₁ i ^ s) = (powOpK v n₁ i ^ s) ∘ₗ f.toFun := by
      intro s; induction s with
      | zero => simp [Module.End.one_eq_id]
      | succ s ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, f.map_powOpK i, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
    have hconj : kronMap f.toFun g.toFun ∘ₗ
        (permLin (g2SplitEquiv m₁ m₂) ∘ₗ divPowE v (m₁ + m₂) i r ∘ₗ
          permLin (g2SplitEquiv m₁ m₂).symm) =
        (permLin (g2SplitEquiv n₁ n₂) ∘ₗ divPowE v (n₁ + n₂) i r ∘ₗ
          permLin (g2SplitEquiv n₁ n₂).symm) ∘ₗ kronMap f.toFun g.toFun := by
      rw [divPowE_split v m₁ m₂ i r, divPowE_split v n₁ n₂ i r,
        comp_finset_sum_left, comp_finset_sum_right]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [LinearMap.comp_smul, LinearMap.smul_comp, kronMap_comp, kronMap_comp]
      congr 1
      have h1 : f.toFun ∘ₗ (divPowE v m₁ i (r - s) ∘ₗ powOpK v m₁ i ^ s) =
          (divPowE v n₁ i (r - s) ∘ₗ powOpK v n₁ i ^ s) ∘ₗ f.toFun := by
        rw [← LinearMap.comp_assoc, f.map_divPowE i (r - s), LinearMap.comp_assoc, hKpow s,
          ← LinearMap.comp_assoc]
      rw [h1, g.map_divPowE i s]
    refine LinearMap.ext fun x ↦ ?_
    have hstep := congrArg
      (fun L ↦ permLin (g2SplitEquiv n₁ n₂).symm (L (permLin (g2SplitEquiv m₁ m₂) x))) hconj
    simp only [LinearMap.comp_apply] at hstep ⊢
    have hm : permLin (g2SplitEquiv m₁ m₂).symm (permLin (g2SplitEquiv m₁ m₂) x) = x := by
      have := congrArg (fun L ↦ L x) (permLin_symm_comp (F := F) (g2SplitEquiv m₁ m₂))
      simpa [LinearMap.comp_apply] using this
    have hn (y : g2FundPowIdx (n₁ + n₂) → F) :
        permLin (g2SplitEquiv n₁ n₂).symm (permLin (g2SplitEquiv n₁ n₂) y) = y := by
      have := congrArg (fun L ↦ L y) (permLin_symm_comp (F := F) (g2SplitEquiv n₁ n₂))
      simpa [LinearMap.comp_apply] using this
    rw [hm, hn] at hstep
    exact hstep
  map_divPowF i r := by
    have hKpow : ∀ s : ℕ,
        g.toFun ∘ₗ (powOpKInv v m₂ i ^ s) = (powOpKInv v n₂ i ^ s) ∘ₗ g.toFun := by
      intro s; induction s with
      | zero => simp [Module.End.one_eq_id]
      | succ s ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, g.map_powOpKInv i, LinearMap.comp_assoc, ih,
          ← LinearMap.comp_assoc]
    have hconj : kronMap f.toFun g.toFun ∘ₗ
        (permLin (g2SplitEquiv m₁ m₂) ∘ₗ divPowF v (m₁ + m₂) i r ∘ₗ
          permLin (g2SplitEquiv m₁ m₂).symm) =
        (permLin (g2SplitEquiv n₁ n₂) ∘ₗ divPowF v (n₁ + n₂) i r ∘ₗ
          permLin (g2SplitEquiv n₁ n₂).symm) ∘ₗ kronMap f.toFun g.toFun := by
      rw [divPowF_split v m₁ m₂ i r, divPowF_split v n₁ n₂ i r,
        comp_finset_sum_left, comp_finset_sum_right]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [LinearMap.comp_smul, LinearMap.smul_comp, kronMap_comp, kronMap_comp]
      congr 1
      have h2 : g.toFun ∘ₗ (divPowF v m₂ i s ∘ₗ powOpKInv v m₂ i ^ (r - s)) =
          (divPowF v n₂ i s ∘ₗ powOpKInv v n₂ i ^ (r - s)) ∘ₗ g.toFun := by
        rw [← LinearMap.comp_assoc, g.map_divPowF i s, LinearMap.comp_assoc, hKpow (r - s),
          ← LinearMap.comp_assoc]
      rw [f.map_divPowF i (r - s), h2]
    refine LinearMap.ext fun x ↦ ?_
    have hstep := congrArg
      (fun L ↦ permLin (g2SplitEquiv n₁ n₂).symm (L (permLin (g2SplitEquiv m₁ m₂) x))) hconj
    simp only [LinearMap.comp_apply] at hstep ⊢
    have hm : permLin (g2SplitEquiv m₁ m₂).symm (permLin (g2SplitEquiv m₁ m₂) x) = x := by
      have := congrArg (fun L ↦ L x) (permLin_symm_comp (F := F) (g2SplitEquiv m₁ m₂))
      simpa [LinearMap.comp_apply] using this
    have hn (y : g2FundPowIdx (n₁ + n₂) → F) :
        permLin (g2SplitEquiv n₁ n₂).symm (permLin (g2SplitEquiv n₁ n₂) y) = y := by
      have := congrArg (fun L ↦ L y) (permLin_symm_comp (F := F) (g2SplitEquiv n₁ n₂))
      simpa [LinearMap.comp_apply] using this
    rw [hm, hn] at hstep
    exact hstep

@[simp] lemma tensor_toFun {v : Fˣ} {m₁ n₁ m₂ n₂ : ℕ}
    (f : G2LusModHom v m₁ n₁) (g : G2LusModHom v m₂ n₂) :
    (f.tensor g).toFun =
      permLin (g2SplitEquiv n₁ n₂).symm ∘ₗ kronMap f.toFun g.toFun ∘ₗ
        permLin (g2SplitEquiv m₁ m₂) := rfl

end G2LusModHom

end LusztigHom

end G2Quantum

end CategoryTheory
