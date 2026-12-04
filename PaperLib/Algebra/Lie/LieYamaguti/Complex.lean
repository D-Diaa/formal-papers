module

public import PaperLib.Algebra.Lie.LieYamaguti.Derivation

/-!
# Yamaguti Coboundary Operator and Cochain Complex Identities

This module defines the Yamaguti coboundary operators `deltaOne` (degree `1 → (2, 3)`) and
`delta` (degree `(2n, 2n+1) → (2n+2, 2n+3)`) for a Lie–Yamaguti representation, derives their
coordinate pair-omission evaluation formulas, identifies `deltaOne` with degree `n = 0` of `delta`,
and proves `δ² = 0` in all degrees (`delta_comp_delta` and `delta_comp_deltaOne`).

## Main declarations

- `LieYamagutiRep.deltaOneI`, `LieYamagutiRep.deltaOneII`, `LieYamagutiRep.deltaOne`: Yamaguti
  coboundary in degree `1 → (2, 3)`.
- `LieYamagutiRep.deltaEvenSum`, `LieYamagutiRep.deltaOddSum`, `LieYamagutiRep.deltaI`,
  `LieYamagutiRep.deltaII`, `LieYamagutiRep.delta`: Yamaguti coboundary in degrees
  `(2n, 2n+1) → (2n+2, 2n+3)`, with explicit coordinate formulas `deltaI_apply` and `deltaII_apply`.
- `LieYamagutiRep.deltaOneI_eq_tailBI`, `LieYamagutiRep.deltaOneII_eq_deltaII`,
  `LieYamagutiRep.deltaOne_eq_delta`: embedding of `deltaOne` as the `n = 0` case of `delta`.
- `LieYamagutiRep.delta_comp_delta`, `LieYamagutiRep.delta_comp_deltaOne`: Yamaguti's cochain
  complex identity `δ² = 0` in all degrees.
-/

public section

namespace PaperLib

universe u v w

namespace LieYamagutiRep

section FinHelpers

private lemma fin_init_update_last {α : Type*} {m : ℕ} (X : Fin (m + 1) → α) (u : α) :
    Fin.init (Function.update X (Fin.last m) u) = Fin.init X := by
  funext k; exact Function.update_of_ne (Fin.castSucc_ne_last k) u X

private lemma fin_init_update_castSucc {α : Type*} {m : ℕ} (X : Fin (m + 1) → α) (i : Fin m)
    (u : α) : Fin.init (Function.update X i.castSucc u) = Function.update (Fin.init X) i u := by
  funext k; by_cases hk : k = i <;> simp [Fin.init_def, hk]

private lemma fin_init_removeNth_castSucc {α : Type*} {m : ℕ} (X : Fin (m + 2) → α)
    (k : Fin (m + 1)) : Fin.init (Fin.removeNth k.castSucc X) = Fin.removeNth k (Fin.init X) := by
  funext i
  simp only [Fin.init_def, Fin.removeNth_apply]
  congr 1
  ext
  simp only [Fin.succAbove, Fin.val_castSucc, Fin.lt_def]
  split_ifs <;> simp

private lemma fin_removeNth_castSucc_last {α : Type*} {m : ℕ} (X : Fin (m + 2) → α)
    (k : Fin (m + 1)) : Fin.removeNth k.castSucc X (Fin.last m) = X (Fin.last (m + 1)) := by
  simp only [Fin.removeNth_apply]
  congr 1
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs with h
  · exfalso; have := Fin.isLt k; omega
  · simp

private lemma fin_removeNth_castSucc_castSucc {α : Type*} {m : ℕ} (X : Fin (m + 2) → α)
    (k : Fin (m + 1)) (s : Fin m) :
    Fin.removeNth k.castSucc X s.castSucc = Fin.removeNth k (Fin.init X) s := by
  rw [← fin_init_removeNth_castSucc]; rfl

end FinHelpers

/-! ### Yamaguti coboundary operators -/

section Coboundaries

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [LieYamagutiAlgebra R L]
variable [AddCommGroup V] [Module R V]

/-- Degree-`1` Yamaguti coboundary component `δ_I : C¹(L, V) →ₗ[R] C²(L, V)`. -/
@[expose] def deltaOneI (rep : LieYamagutiRep R L V) :
    LieYamagutiCochain R L V 1 →ₗ[R] LieYamagutiCochain R L V 2 where
  toFun f :=
    let f₁ := LieYamagutiCochain.toOne f
    LieYamagutiCochain.ofTwo
      (LinearMap.mk₂ R
        (fun a b ↦ rep.rho a (f₁ b) - rep.rho b (f₁ a) -
          f₁ (LieYamagutiAlgebra.bracket (R := R) a b))
        (fun a₁ a₂ b ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun r a b ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
        (fun a b₁ b₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun r a b ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub]))
      (fun a ↦ by simp)
  map_add' f₁ f₂ := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofTwo_apply, LinearMap.mk₂_apply, map_add, LinearMap.add_apply,
      LieYamagutiCochain.add_apply]
    abel
  map_smul' r f := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofTwo_apply, LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply,
      LieYamagutiCochain.smul_apply, RingHom.id_apply, smul_sub]

@[simp] theorem deltaOneI_apply (rep : LieYamagutiRep R L V) (f : LieYamagutiCochain R L V 1)
    (x : Fin 2 → L) :
    deltaOneI rep f x =
      rep.rho (x 0) (LieYamagutiCochain.toOne f (x 1)) -
        rep.rho (x 1) (LieYamagutiCochain.toOne f (x 0)) -
        LieYamagutiCochain.toOne f (LieYamagutiAlgebra.bracket (R := R) (x 0) (x 1)) := rfl

@[simp] theorem toTwo_deltaOneI (rep : LieYamagutiRep R L V) (f : LieYamagutiCochain R L V 1)
    (a b : L) :
    LieYamagutiCochain.toTwo (deltaOneI rep f) a b =
      rep.rho a (LieYamagutiCochain.toOne f b) - rep.rho b (LieYamagutiCochain.toOne f a) -
        LieYamagutiCochain.toOne f (LieYamagutiAlgebra.bracket (R := R) a b) := by
  simp [LieYamagutiCochain.toTwo_apply]

/-- Degree-`1` Yamaguti coboundary component `δ_II : C¹(L, V) →ₗ[R] C³(L, V)`. -/
@[expose] def deltaOneII (rep : LieYamagutiRep R L V) :
    LieYamagutiCochain R L V 1 →ₗ[R] LieYamagutiCochain R L V 3 where
  toFun f :=
    let f₁ := LieYamagutiCochain.toOne f
    LieYamagutiCochain.ofThree
      { toFun := fun a ↦ LinearMap.mk₂ R
          (fun b c ↦ rep.theta b c (f₁ a) - rep.theta a c (f₁ b) + rep.D a b (f₁ c) -
            f₁ (LieYamagutiAlgebra.triple (R := R) a b c))
          (fun b₁ b₂ c ↦ by simp only [map_add, LinearMap.add_apply]; abel)
          (fun r b c ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_add])
          (fun b c₁ c₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
          (fun r b c ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_add])
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ by
          simp only [LinearMap.add_apply, LinearMap.mk₂_apply, map_add]; abel
        map_smul' := fun r a ↦ LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ by
          simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.mk₂_apply, map_smul,
            smul_sub, smul_add] }
      (fun a c ↦ by simp)
  map_add' f₁ f₂ := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofThree_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.mk₂_apply, map_add, LinearMap.add_apply, LieYamagutiCochain.add_apply]
    abel
  map_smul' r f := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofThree_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, LieYamagutiCochain.smul_apply,
      RingHom.id_apply, smul_sub, smul_add]

@[simp] theorem deltaOneII_apply (rep : LieYamagutiRep R L V) (f : LieYamagutiCochain R L V 1)
    (x : Fin 3 → L) :
    deltaOneII rep f x =
      rep.theta (x 1) (x 2) (LieYamagutiCochain.toOne f (x 0)) -
        rep.theta (x 0) (x 2) (LieYamagutiCochain.toOne f (x 1)) +
        rep.D (x 0) (x 1) (LieYamagutiCochain.toOne f (x 2)) -
        LieYamagutiCochain.toOne f
          (LieYamagutiAlgebra.triple (R := R) (x 0) (x 1) (x 2)) := rfl

@[simp] theorem toThree_deltaOneII (rep : LieYamagutiRep R L V) (f : LieYamagutiCochain R L V 1)
    (a b c : L) :
    LieYamagutiCochain.toThree (deltaOneII rep f) a b c =
      rep.theta b c (LieYamagutiCochain.toOne f a) -
        rep.theta a c (LieYamagutiCochain.toOne f b) +
        rep.D a b (LieYamagutiCochain.toOne f c) -
        LieYamagutiCochain.toOne f (LieYamagutiAlgebra.triple (R := R) a b c) := by
  simp [LieYamagutiCochain.toThree_apply]

/-- Yamaguti coboundary operator `δ : C(L, V) →ₗ[R] C^{(2, 3)}(L, V)` in degree `1 → (2, 3)`. -/
@[expose] def deltaOne (rep : LieYamagutiRep R L V) :
    LieYamagutiDiagCochain R L V →ₗ[R] LieYamagutiPairedCochain R L V 1 where
  toFun f := (deltaOneI rep f.toCochain, deltaOneII rep f.toCochain)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (map_smul _ _ _)

@[simp] theorem deltaOne_fst (rep : LieYamagutiRep R L V) (f : LieYamagutiDiagCochain R L V) :
    (deltaOne rep f).1 = deltaOneI rep f.toCochain := rfl

@[simp] theorem deltaOne_snd (rep : LieYamagutiRep R L V) (f : LieYamagutiDiagCochain R L V) :
    (deltaOne rep f).2 = deltaOneII rep f.toCochain := rfl

/-- Alternating pair-derivation sum `Δ_ev^{(n)} : C^{2n}(L, V) →ₗ[R] C^{2n+2}(L, V)`. -/
def deltaEvenSum (rep : LieYamagutiRep R L V) {n : ℕ} :
    LieYamagutiCochain R L V (2 * n) →ₗ[R] LieYamagutiCochain R L V (2 * n + 2) :=
  ∑ k : Fin n, ((-1 : R) ^ (n + k.val)) • pairDerivEven rep k.castSucc

/-- Alternating pair-derivation sum `Δ^{(n+1)} : C^{2n+1}(L, V) →ₗ[R] C^{2n+3}(L, V)`. -/
def deltaOddSum (rep : LieYamagutiRep R L V) {n : ℕ} :
    LieYamagutiCochain R L V (2 * n + 1) →ₗ[R] LieYamagutiCochain R L V (2 * n + 3) :=
  ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) • pairDerivOdd rep k

/-- Even Yamaguti coboundary component `δ_I : C^{(2n, 2n+1)}(L, V) →ₗ[R] C^{2n+2}(L, V)`. -/
def deltaI (rep : LieYamagutiRep R L V) {n : ℕ} :
    LieYamagutiPairedCochain R L V n →ₗ[R] LieYamagutiCochain R L V (2 * n + 2) :=
  (deltaEvenSum rep).comp (LinearMap.fst R _ _) + (tailBI rep).comp (LinearMap.snd R _ _)

/-- Odd Yamaguti coboundary component `δ_II : C^{2n+1}(L, V) →ₗ[R] C^{2n+3}(L, V)`. -/
@[expose] def deltaII (rep : LieYamagutiRep R L V) {n : ℕ} :
    LieYamagutiCochain R L V (2 * n + 1) →ₗ[R] LieYamagutiCochain R L V (2 * n + 3) :=
  tailBII rep + deltaOddSum rep

/-- Yamaguti coboundary `δ : C^{(2n, 2n+1)}(L, V) →ₗ[R] C^{(2n+2, 2n+3)}(L, V)`. -/
@[expose] def delta (rep : LieYamagutiRep R L V) {n : ℕ} :
    LieYamagutiPairedCochain R L V n →ₗ[R] LieYamagutiPairedCochain R L V (n + 1) :=
  LinearMap.prod (deltaI rep) ((deltaII rep).comp (LinearMap.snd R _ _))

@[simp] theorem delta_fst (rep : LieYamagutiRep R L V) {n : ℕ}
    (fg : LieYamagutiPairedCochain R L V n) :
    (delta rep fg).1 = deltaI rep fg := rfl

@[simp] theorem delta_snd (rep : LieYamagutiRep R L V) {n : ℕ}
    (fg : LieYamagutiPairedCochain R L V n) :
    (delta rep fg).2 = deltaII rep fg.2 := rfl

theorem deltaEvenSum_eq_sum (rep : LieYamagutiRep R L V) {n : ℕ}
    (f : LieYamagutiCochain R L V (2 * n)) :
    deltaEvenSum rep f =
      ∑ k : Fin n, ((-1 : R) ^ (n + k.val)) • pairDerivEven rep k.castSucc f := by
  simp [deltaEvenSum]

theorem deltaOddSum_eq_sum (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) :
    deltaOddSum rep g =
      ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) • pairDerivOdd rep k g := by
  simp [deltaOddSum]

theorem deltaI_eq (rep : LieYamagutiRep R L V) {n : ℕ}
    (fg : LieYamagutiPairedCochain R L V n) :
    deltaI rep fg = tailBI rep fg.2 + deltaEvenSum rep fg.1 := by
  simp [deltaI, add_comm]

theorem deltaII_eq (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) :
    deltaII rep g = tailBII rep g + deltaOddSum rep g := rfl

theorem deltaEvenSum_pairTuple (rep : LieYamagutiRep R L V) {n : ℕ}
    (f : LieYamagutiCochain R L V (2 * n)) (X : Fin (n + 1) → L × L) :
    deltaEvenSum rep f (LieYamagutiCochain.pairTuple X) =
      ∑ k : Fin n, ((-1 : R) ^ (n + k.val)) •
        pairDerivEven rep k.castSucc f (LieYamagutiCochain.pairTuple X) := by
  simp [deltaEvenSum]

theorem deltaOddSum_pairOddTuple (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) (X : Fin (n + 1) → L × L) (z : L) :
    deltaOddSum rep g (LieYamagutiCochain.pairOddTuple X z) =
      ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) •
        pairDerivOdd rep k g (LieYamagutiCochain.pairOddTuple X z) := by
  simp [deltaOddSum]

/-- Coordinate evaluation formula for `δ_I(f, g)` matching the pair-omission form of the
Yamaguti coboundary. -/
theorem deltaI_apply (rep : LieYamagutiRep R L V) {n : ℕ}
    (fg : LieYamagutiPairedCochain R L V n) (x : Fin (2 * n + 2) → L) :
    deltaI rep fg x =
      let X := LieYamagutiCochain.tuplePairs (n := n + 1) x
      tailBI rep fg.2 (LieYamagutiCochain.pairTuple X) +
        ∑ k : Fin n, ((-1 : R) ^ (n + k.val)) •
          pairDerivEven rep k.castSucc fg.1 (LieYamagutiCochain.pairTuple X) := by
  have hx : x = LieYamagutiCochain.pairTuple (LieYamagutiCochain.tuplePairs (n := n + 1) x) :=
    (LieYamagutiCochain.pairTuple_tuplePairs (n := n + 1) x).symm
  conv_lhs => rw [hx, deltaI_eq, LieYamagutiCochain.add_apply, deltaEvenSum_pairTuple]

/-- Coordinate evaluation formula for `δ_II(g)` matching the pair-omission form of the
Yamaguti coboundary. -/
theorem deltaII_apply (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) (x : Fin (2 * n + 3) → L) :
    deltaII rep g x =
      let X := LieYamagutiCochain.tuplePairs (n := n + 1) (Fin.init x)
      let z := x (Fin.last (2 * n + 2))
      tailBII rep g (LieYamagutiCochain.pairOddTuple X z) +
        ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) •
          pairDerivOdd rep k g (LieYamagutiCochain.pairOddTuple X z) := by
  have hx : x =
      LieYamagutiCochain.pairOddTuple (LieYamagutiCochain.tuplePairs (n := n + 1) (Fin.init x))
        (x (Fin.last (2 * n + 2))) :=
    (LieYamagutiCochain.pairOddTuple_init_last (n := n + 1) x).symm
  conv_lhs => rw [hx, deltaII_eq, LieYamagutiCochain.add_apply, deltaOddSum_pairOddTuple]

/-- Degree-`1` coboundary `δ_I` coincides with the `n = 0` tail operator `tailBI`. -/
theorem deltaOneI_eq_tailBI (rep : LieYamagutiRep R L V) (f : LieYamagutiCochain R L V 1) :
    deltaOneI rep f = tailBI rep (n := 0) f := by
  ext x
  let X : Fin 1 → L × L := fun _ ↦ (x 0, x 1)
  have hx : x = LieYamagutiCochain.pairTuple X := funext fun i ↦ by
    fin_cases i
    · exact (LieYamagutiCochain.pairTuple_even X 0).symm
    · exact (LieYamagutiCochain.pairTuple_odd X 0).symm
  rw [hx, tailBI_pairTuple]
  have hp1 : ∀ a : L, LieYamagutiCochain.pairOddTuple (Fin.init X) a = fun _ ↦ a := fun a ↦
    funext fun i ↦ by
      fin_cases i
      exact LieYamagutiCochain.pairOddTuple_last (Fin.init X) a
  have hx0 : LieYamagutiCochain.pairTuple X 0 = x 0 := LieYamagutiCochain.pairTuple_even X 0
  have hx1 : LieYamagutiCochain.pairTuple X 1 = x 1 := LieYamagutiCochain.pairTuple_odd X 0
  simp only [deltaOneI_apply, hp1, LieYamagutiCochain.toOne_apply, hx0, hx1]
  rfl

/-- Degree-`1` coboundary `δ_II` coincides with the `n = 0` odd coboundary `deltaII`. -/
theorem deltaOneII_eq_deltaII (rep : LieYamagutiRep R L V) (f : LieYamagutiCochain R L V 1) :
    deltaOneII rep f = deltaII rep (n := 0) f := by
  ext x
  let X : Fin 1 → L × L := fun _ ↦ (x 0, x 1)
  have hx : x = LieYamagutiCochain.pairOddTuple X (x 2) := funext fun i ↦ by
    fin_cases i
    · exact (LieYamagutiCochain.pairOddTuple_even X (x 2) 0).symm
    · exact (LieYamagutiCochain.pairOddTuple_odd X (x 2) 0).symm
    · exact (LieYamagutiCochain.pairOddTuple_last X (x 2)).symm
  rw [hx, deltaII_eq]
  simp only [LieYamagutiCochain.add_apply, tailBII_pairOddTuple, deltaOddSum_pairOddTuple,
    pairDerivOdd_pairOddTuple]
  rw [Fin.sum_univ_one]
  have hsum0 :
      (∑ r ∈ Finset.univ.filter (fun r : Fin 0 ↦ (0 : Fin 1).val ≤ r.val),
        pairActOdd f (pairTripleOp R (X 0)) r (Fin.removeNth 0 X) (x 2)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ r.elim0
  have hp1 : ∀ a : L, LieYamagutiCochain.pairOddTuple (Fin.init X) a = fun _ ↦ a := fun a ↦
    funext fun i ↦ by
      fin_cases i
      exact LieYamagutiCochain.pairOddTuple_last (Fin.init X) a
  have hp2 : ∀ a : L, LieYamagutiCochain.pairOddTuple (Fin.removeNth 0 X) a = fun _ ↦ a :=
    fun a ↦ funext fun i ↦ by
      fin_cases i
      exact LieYamagutiCochain.pairOddTuple_last (Fin.removeNth 0 X) a
  have hx0 : LieYamagutiCochain.pairOddTuple X (x 2) 0 = x 0 :=
    LieYamagutiCochain.pairOddTuple_even X (x 2) 0
  have hx1 : LieYamagutiCochain.pairOddTuple X (x 2) 1 = x 1 :=
    LieYamagutiCochain.pairOddTuple_odd X (x 2) 0
  have hx2 : LieYamagutiCochain.pairOddTuple X (x 2) 2 = x 2 :=
    LieYamagutiCochain.pairOddTuple_last X (x 2)
  rw [hsum0, sub_zero]
  simp only [deltaOneII_apply, hp1, hp2, hx0, hx1, hx2, LieYamagutiCochain.toOne_apply,
    pairTripleOp_apply, Fin.val_zero, add_zero, pow_zero, one_smul]
  change rep.theta (x 1) (x 2) (f fun _ ↦ x 0) - rep.theta (x 0) (x 2) (f fun _ ↦ x 1) +
      rep.D (x 0) (x 1) (f fun _ ↦ x 2) -
      f (fun _ ↦ LieYamagutiAlgebra.triple (R := R) (x 0) (x 1) (x 2)) =
    rep.theta (x 1) (x 2) (f fun _ ↦ x 0) - rep.theta (x 0) (x 2) (f fun _ ↦ x 1) +
      (rep.D (x 0) (x 1) (f fun _ ↦ x 2) -
        f (fun _ ↦ LieYamagutiAlgebra.triple (R := R) (x 0) (x 1) (x 2)))
  abel

/-- Embeds the degree-`1` coboundary `δ(f, f)` as `δ(0, f)` at degree `n = 0`. -/
theorem deltaOne_eq_delta (rep : LieYamagutiRep R L V) (d : LieYamagutiDiagCochain R L V) :
    deltaOne rep d = delta rep (n := 0) (0, d.toCochain) := by
  ext x
  · simp [deltaOneI_eq_tailBI, deltaI_eq, deltaEvenSum]
  · simp [deltaOneII_eq_deltaII]

end Coboundaries

/-! ### Proof that `δ² = 0` in all degrees -/

section FinInvolution

private lemma fin_le_succAbove_iff_of_le {n : ℕ} {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) (s : Fin n) : p.val ≤ (q.succAbove s).val ↔ p.val ≤ s.val := by
  by_cases hs : s.castSucc < q
  · rw [Fin.succAbove_of_castSucc_lt q s hs, Fin.val_castSucc]
  · have hle : q ≤ s.castSucc := Fin.not_lt.mp hs
    rw [Fin.succAbove_of_le_castSucc q s hle, Fin.val_succ]
    have h1 : p.val ≤ q.val := hpq
    have h2 : q.val ≤ s.val := hle
    omega

private lemma fin_predAbove_val_of_le {n : ℕ} {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) : (q.predAbove p).val = p.val := by
  rw [Fin.predAbove_of_le_castSucc q p hpq]; rfl

private lemma fin_succAbove_val_of_le {n : ℕ} {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) : (p.succAbove q).val = q.val + 1 := by
  rw [Fin.succAbove_of_le_castSucc p q hpq, Fin.val_succ]

private lemma fin_succ_le_predAbove_succAbove_iff {n : ℕ} {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) (s : Fin n) :
    (p.succAbove q).val ≤ ((q.predAbove p).succAbove s).val ↔ q.val ≤ s.val := by
  rw [fin_succAbove_val_of_le hpq]
  have hqp : (q.predAbove p).val = p.val := fin_predAbove_val_of_le hpq
  have h1 : p.val ≤ q.val := hpq
  by_cases hs : s.castSucc < q.predAbove p
  · rw [Fin.succAbove_of_castSucc_lt _ _ hs, Fin.val_castSucc]
    have h2 : s.val < (q.predAbove p).val := hs
    omega
  · have hle : q.predAbove p ≤ s.castSucc := Fin.not_lt.mp hs
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
    omega

private lemma fin_sum_filter_ge_succAbove {M : Type*} [AddCommMonoid M] {n : ℕ}
    (m : ℕ) (q : Fin (n + 1)) (F : Fin (n + 1) → M) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ m ≤ r.val), F r) =
      (if m ≤ q.val then F q else 0) +
        ∑ s : Fin n, if m ≤ (q.succAbove s).val then F (q.succAbove s) else 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_succAbove _ q]

private lemma fin_involution_sum_zero {M : Type*} [AddCommGroup M] {n : ℕ}
    (H : Fin (n + 2) → Fin (n + 1) → M)
    (hpair : ∀ (p : Fin (n + 2)) (q : Fin (n + 1)), p ≤ q.castSucc →
      H p q + H (p.succAbove q) (q.predAbove p) = 0) :
    (∑ p : Fin (n + 2), ∑ q : Fin (n + 1), H p q) = 0 := by
  classical
  let ι : Fin (n + 2) × Fin (n + 1) → Fin (n + 2) × Fin (n + 1) :=
    fun pq ↦ (pq.1.succAbove pq.2, pq.2.predAbove pq.1)
  have hι_invol : ∀ pq : Fin (n + 2) × Fin (n + 1), ι (ι pq) = pq := fun ⟨p, q⟩ ↦
    Prod.ext (Fin.succAbove_succAbove_predAbove p q) (Fin.predAbove_predAbove_succAbove p q)
  have hprod :
      (∑ p : Fin (n + 2), ∑ q : Fin (n + 1), H p q) =
        ∑ pq : Fin (n + 2) × Fin (n + 1), H pq.1 pq.2 :=
    (Fintype.sum_prod_type (fun pq : Fin (n + 2) × Fin (n + 1) ↦ H pq.1 pq.2)).symm
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun pq : Fin (n + 2) × Fin (n + 1) ↦ pq.1 ≤ pq.2.castSucc)]
  have hbij :
      ∑ pq ∈ Finset.univ.filter (fun pq : Fin (n + 2) × Fin (n + 1) ↦ ¬pq.1 ≤ pq.2.castSucc),
          H pq.1 pq.2 =
        ∑ pq ∈ Finset.univ.filter (fun pq : Fin (n + 2) × Fin (n + 1) ↦ pq.1 ≤ pq.2.castSucc),
          H (ι pq).1 (ι pq).2 := by
    refine Finset.sum_nbij' ι ι ?_ ?_ (fun pq _ ↦ hι_invol pq) (fun pq _ ↦ hι_invol pq)
      (fun pq _ ↦ by rw [hι_invol pq])
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hpq ⊢
      have h1 : (p.succAbove q).val = q.val := by
        rw [Fin.succAbove_of_castSucc_lt p q hpq, Fin.val_castSucc]
      have h2 : (q.predAbove p).val = p.val - 1 := by
        rw [Fin.predAbove_of_castSucc_lt q p hpq, Fin.val_pred]
      have hlt : q.val < p.val := hpq
      change (p.succAbove q).val ≤ (q.predAbove p).val
      omega
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hpq ⊢
      have h1 : (p.succAbove q).val = q.val + 1 := fin_succAbove_val_of_le hpq
      have h2 : (q.predAbove p).val = p.val := fin_predAbove_val_of_le hpq
      have hle : p.val ≤ q.val := hpq
      change (q.predAbove p).val < (p.succAbove q).val
      omega
  rw [hbij, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun pq hpq ↦ hpair pq.1 pq.2 (Finset.mem_filter.mp hpq).2

private lemma neg_one_pow_pair_zero {R : Type u} [CommRing R] {n : ℕ}
    {p : Fin (n + 2)} {q : Fin (n + 1)} (hpq : p ≤ q.castSucc) :
    (-1 : R) ^ ((n + 1) + p.val) * (-1 : R) ^ (n + q.val) +
      (-1 : R) ^ ((n + 1) + (p.succAbove q).val) * (-1 : R) ^ (n + (q.predAbove p).val) = 0 := by
  rw [fin_succAbove_val_of_le hpq, fin_predAbove_val_of_le hpq, ← pow_add, ← pow_add]
  have he1 : (n + 1 + p.val) + (n + q.val) = (2 * n + p.val + q.val) + 1 := by omega
  have he2 : (n + 1 + (q.val + 1)) + (n + p.val) = (2 * n + p.val + q.val) + 2 := by omega
  rw [he1, he2, pow_succ, pow_succ, pow_succ]
  ring

end FinInvolution

section DoubleSumSwap

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

private lemma pairActEven_pairActEven_comm_ne {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (T₁ T₂ : L →ₗ[R] L) {r s : Fin n} (hrs : r ≠ s) (W : Fin n → L × L) :
    (pairActEven f T₂ s (Function.update W r (T₁ (W r).1, (W r).2)) +
      pairActEven f T₂ s (Function.update W r ((W r).1, T₁ (W r).2))) =
    (pairActEven f T₁ r (Function.update W s (T₂ (W s).1, (W s).2)) +
      pairActEven f T₁ r (Function.update W s ((W s).1, T₂ (W s).2))) := by
  simp only [pairActEven_def, Function.update_of_ne hrs, Function.update_of_ne hrs.symm]
  have hcomm : ∀ u v : L × L,
      Function.update (Function.update W r u) s v =
        Function.update (Function.update W s v) r u :=
    fun u v ↦ Function.update_comm hrs u v W
  simp only [hcomm]
  abel

private lemma pairActOdd_pairActOdd_comm_ne {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (T₁ T₂ : L →ₗ[R] L) {r s : Fin n} (hrs : r ≠ s) (W : Fin n → L × L) (z : L) :
    (pairActOdd g T₂ s (Function.update W r (T₁ (W r).1, (W r).2)) z +
      pairActOdd g T₂ s (Function.update W r ((W r).1, T₁ (W r).2)) z) =
    (pairActOdd g T₁ r (Function.update W s (T₂ (W s).1, (W s).2)) z +
      pairActOdd g T₁ r (Function.update W s ((W s).1, T₂ (W s).2)) z) := by
  simp only [pairActOdd_def, Function.update_of_ne hrs, Function.update_of_ne hrs.symm]
  have hcomm : ∀ u v : L × L,
      Function.update (Function.update W r u) s v =
        Function.update (Function.update W s v) r u :=
    fun u v ↦ Function.update_comm hrs u v W
  simp only [hcomm]
  abel

private lemma pairActEven_double_sum_sub {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (T₁ T₂ : L →ₗ[R] L) {q' q : Fin (n + 1)} (hq : q'.val ≤ q.val) (W : Fin n → L × L) :
    (∑ r : Fin n, if q'.val ≤ r.val then
        ∑ s : Fin n, if q.val ≤ s.val then
          pairActEven f T₂ s (Function.update W r (T₁ (W r).1, (W r).2)) +
            pairActEven f T₂ s (Function.update W r ((W r).1, T₁ (W r).2))
        else 0
      else 0) -
    (∑ s : Fin n, if q.val ≤ s.val then
        ∑ r : Fin n, if q'.val ≤ r.val then
          pairActEven f T₁ r (Function.update W s (T₂ (W s).1, (W s).2)) +
            pairActEven f T₁ r (Function.update W s ((W s).1, T₂ (W s).2))
        else 0
      else 0) =
      ∑ s : Fin n, if q.val ≤ s.val then pairActEven f (T₂ ∘ₗ T₁ - T₁ ∘ₗ T₂) s W else 0 := by
  have hpush : ∀ (P : Prop) [Decidable P] (h : Fin n → V),
      (if P then ∑ x : Fin n, h x else 0) = ∑ x : Fin n, if P then h x else 0 :=
    fun P _ h ↦ by split_ifs <;> simp
  simp_rw [hpush]
  rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  by_cases hs : q.val ≤ s.val
  · simp only [hs, ↓reduceIte]
    have hqs : q'.val ≤ s.val := le_trans hq hs
    rw [Finset.sum_eq_single s]
    · simp only [hqs, ↓reduceIte]
      exact pairActEven_comm f T₂ T₁ s W
    · intro r _ hrs
      by_cases hr : q'.val ≤ r.val
      · simp only [hr, ↓reduceIte]
        rw [pairActEven_pairActEven_comm_ne f T₁ T₂ hrs W, sub_self]
      · simp only [hr, ↓reduceIte, sub_self]
    · simp
  · simp [hs]

private lemma pairActOdd_double_sum_sub {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (T₁ T₂ : L →ₗ[R] L) {q' q : Fin (n + 1)} (hq : q'.val ≤ q.val) (W : Fin n → L × L)
    (z : L) :
    (∑ r : Fin n, if q'.val ≤ r.val then
        ∑ s : Fin n, if q.val ≤ s.val then
          pairActOdd g T₂ s (Function.update W r (T₁ (W r).1, (W r).2)) z +
            pairActOdd g T₂ s (Function.update W r ((W r).1, T₁ (W r).2)) z
        else 0
      else 0) -
    (∑ s : Fin n, if q.val ≤ s.val then
        ∑ r : Fin n, if q'.val ≤ r.val then
          pairActOdd g T₁ r (Function.update W s (T₂ (W s).1, (W s).2)) z +
            pairActOdd g T₁ r (Function.update W s ((W s).1, T₂ (W s).2)) z
        else 0
      else 0) =
      ∑ s : Fin n, if q.val ≤ s.val then pairActOdd g (T₂ ∘ₗ T₁ - T₁ ∘ₗ T₂) s W z else 0 := by
  have hpush : ∀ (P : Prop) [Decidable P] (h : Fin n → V),
      (if P then ∑ x : Fin n, h x else 0) = ∑ x : Fin n, if P then h x else 0 :=
    fun P _ h ↦ by split_ifs <;> simp
  simp_rw [hpush]
  rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  by_cases hs : q.val ≤ s.val
  · simp only [hs, ↓reduceIte]
    have hqs : q'.val ≤ s.val := le_trans hq hs
    rw [Finset.sum_eq_single s]
    · simp only [hqs, ↓reduceIte]
      exact pairActOdd_comm g T₂ T₁ s W z
    · intro r _ hrs
      by_cases hr : q'.val ≤ r.val
      · simp only [hr, ↓reduceIte]
        rw [pairActOdd_pairActOdd_comm_ne g T₁ T₂ hrs W z, sub_self]
      · simp only [hr, ↓reduceIte, sub_self]
    · simp
  · simp [hs]

end DoubleSumSwap

section DeltaSqZero

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [LieYamagutiAlgebra R L]
variable [AddCommGroup V] [Module R V]

private lemma pairActEven_pairDerivEven_self (rep : LieYamagutiRep R L V) {n : ℕ}
    (f : LieYamagutiCochain R L V (2 * n)) (T : L →ₗ[R] L) (k : Fin (n + 1))
    (Y : Fin (n + 1) → L × L) :
    pairActEven (pairDerivEven rep k f) T k Y =
      rep.D (T (Y k).1) (Y k).2 (f (LieYamagutiCochain.pairTuple (Fin.removeNth k Y))) +
        rep.D (Y k).1 (T (Y k).2) (f (LieYamagutiCochain.pairTuple (Fin.removeNth k Y))) -
        ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ k.val ≤ s.val),
          pairActEven f (pairTripleOp R (T (Y k).1, (Y k).2) +
            pairTripleOp R ((Y k).1, T (Y k).2)) s (Fin.removeNth k Y) := by
  rw [pairActEven_def, pairDerivEven_pairTuple, pairDerivEven_pairTuple]
  simp only [Fin.removeNth_update, Function.update_self, pairActEven_add_op, Finset.sum_add_distrib]
  abel

private lemma pairActEven_pairDerivEven_succAbove (rep : LieYamagutiRep R L V) {n : ℕ}
    (f : LieYamagutiCochain R L V (2 * n)) (T : L →ₗ[R] L) (k : Fin (n + 1)) (s₀ : Fin n)
    (Y : Fin (n + 1) → L × L) :
    pairActEven (pairDerivEven rep k f) T (k.succAbove s₀) Y =
      rep.D (Y k).1 (Y k).2 (pairActEven f T s₀ (Fin.removeNth k Y)) -
        ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ k.val ≤ s.val),
          (pairActEven f (pairTripleOp R (Y k)) s
              (Function.update (Fin.removeNth k Y) s₀
                (T ((Fin.removeNth k Y) s₀).1, ((Fin.removeNth k Y) s₀).2)) +
            pairActEven f (pairTripleOp R (Y k)) s
              (Function.update (Fin.removeNth k Y) s₀
                (((Fin.removeNth k Y) s₀).1, T ((Fin.removeNth k Y) s₀).2))) := by
  have hne : k ≠ k.succAbove s₀ := Fin.ne_succAbove k s₀
  rw [pairActEven_def, pairDerivEven_pairTuple, pairDerivEven_pairTuple]
  simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne, Fin.removeNth_apply,
    pairActEven_def, map_add, Finset.sum_add_distrib]
  abel

private lemma pairActOdd_pairDerivOdd_self (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) (T : L →ₗ[R] L) (k : Fin (n + 1))
    (Y : Fin (n + 1) → L × L) (z : L) :
    pairActOdd (pairDerivOdd rep k g) T k Y z =
      rep.D (T (Y k).1) (Y k).2 (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k Y) z)) +
        rep.D (Y k).1 (T (Y k).2) (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k Y) z)) -
        (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ k.val ≤ s.val),
          pairActOdd g (pairTripleOp R (T (Y k).1, (Y k).2) +
            pairTripleOp R ((Y k).1, T (Y k).2)) s (Fin.removeNth k Y) z) -
        g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k Y)
          ((pairTripleOp R (T (Y k).1, (Y k).2) + pairTripleOp R ((Y k).1, T (Y k).2)) z)) := by
  rw [pairActOdd_def, pairDerivOdd_pairOddTuple, pairDerivOdd_pairOddTuple]
  simp only [Fin.removeNth_update, Function.update_self, pairActOdd_add_op, Finset.sum_add_distrib,
    LinearMap.add_apply, g.map_pairOddTuple_update_add_last]
  abel

private lemma pairActOdd_pairDerivOdd_succAbove (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) (T : L →ₗ[R] L) (k : Fin (n + 1)) (s₀ : Fin n)
    (Y : Fin (n + 1) → L × L) (z : L) :
    pairActOdd (pairDerivOdd rep k g) T (k.succAbove s₀) Y z =
      rep.D (Y k).1 (Y k).2 (pairActOdd g T s₀ (Fin.removeNth k Y) z) -
        (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ k.val ≤ s.val),
          (pairActOdd g (pairTripleOp R (Y k)) s
              (Function.update (Fin.removeNth k Y) s₀
                (T ((Fin.removeNth k Y) s₀).1, ((Fin.removeNth k Y) s₀).2)) z +
            pairActOdd g (pairTripleOp R (Y k)) s
              (Function.update (Fin.removeNth k Y) s₀
                (((Fin.removeNth k Y) s₀).1, T ((Fin.removeNth k Y) s₀).2)) z)) -
        pairActOdd g T s₀ (Fin.removeNth k Y) (pairTripleOp R (Y k) z) := by
  have hne : k ≠ k.succAbove s₀ := Fin.ne_succAbove k s₀
  rw [pairActOdd_def, pairDerivOdd_pairOddTuple, pairDerivOdd_pairOddTuple]
  simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne, Fin.removeNth_apply,
    pairActOdd_def, map_add, Finset.sum_add_distrib]
  abel

private lemma pairDerivEven_comm_of_le (rep : LieYamagutiRep R L V) {n : ℕ}
    (f : LieYamagutiCochain R L V (2 * n)) {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) :
    pairDerivEven rep p (pairDerivEven rep q f) =
      pairDerivEven rep (p.succAbove q) (pairDerivEven rep (q.predAbove p) f) := by
  ext x
  have hx : x = LieYamagutiCochain.pairTuple (LieYamagutiCochain.tuplePairs (n := n + 2) x) :=
    (LieYamagutiCochain.pairTuple_tuplePairs (n := n + 2) x).symm
  rw [hx]
  set X := LieYamagutiCochain.tuplePairs (n := n + 2) x
  set p' := p.succAbove q
  set q' := q.predAbove p
  let W := Fin.removeNth q (Fin.removeNth p X)
  have hW₀ : Fin.removeNth q (Fin.removeNth p X) = W := rfl
  have hW : Fin.removeNth q' (Fin.removeNth p' X) = W :=
    (Fin.removeNth_removeNth_eq_swap X q p).symm
  have hXp' : Fin.removeNth p X q = X p' := rfl
  have hXp : Fin.removeNth p' X q' = X p := by
    change X (p'.succAbove q') = X p
    rw [Fin.succAbove_succAbove_predAbove p q]
  have hpq_val : p.val ≤ q.val := hpq
  have hq'_val : q'.val = p.val := fin_predAbove_val_of_le hpq
  have hp'_val : p'.val = q.val + 1 := fin_succAbove_val_of_le hpq
  have hnot : ¬p'.val ≤ q'.val := by omega
  apply eq_of_sub_eq_zero
  simp only [pairDerivEven_pairTuple]
  rw [hW₀, hW, hXp', hXp]
  rw [fin_sum_filter_ge_succAbove p.val q, fin_sum_filter_ge_succAbove p'.val q']
  simp only [hpq_val, ↓reduceIte, hnot, zero_add]
  rw [pairActEven_pairDerivEven_self, hXp', hW₀]
  simp only [pairActEven_pairDerivEven_succAbove, hW₀, hW, hXp', hXp]
  have hfilt1 : ∀ s : Fin n, (p.val ≤ (q.succAbove s).val) ↔ (q'.val ≤ s.val) := fun s ↦ by
    rw [hq'_val]; exact fin_le_succAbove_iff_of_le hpq s
  have hfilt2 : ∀ s : Fin n, (p'.val ≤ (q'.succAbove s).val) ↔ (q.val ≤ s.val) := fun s ↦
    fin_succ_le_predAbove_succAbove_iff hpq s
  simp_rw [hfilt1, hfilt2, Finset.sum_filter]
  have hsplit : ∀ (P : Fin n → Prop) [DecidablePred P] (A B : Fin n → V),
      (∑ s : Fin n, if P s then (A s - B s) else 0) =
        (∑ s : Fin n, if P s then A s else 0) - ∑ s : Fin n, if P s then B s else 0 :=
    fun P _ A B ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> abel
  simp_rw [hsplit]
  set T₁ := pairTripleOp R (X p)
  set T₂ := pairTripleOp R (X p')
  set T₁₂ := pairTripleOp R (T₁ (X p').1, (X p').2) + pairTripleOp R ((X p').1, T₁ (X p').2)
  have hcomm_D :
      rep.D (X p).1 (X p).2 (rep.D (X p').1 (X p').2 (f (LieYamagutiCochain.pairTuple W))) -
        rep.D (X p').1 (X p').2 (rep.D (X p).1 (X p).2 (f (LieYamagutiCochain.pairTuple W))) -
        (rep.D (T₁ (X p').1) (X p').2 (f (LieYamagutiCochain.pairTuple W)) +
          rep.D (X p').1 (T₁ (X p').2) (f (LieYamagutiCochain.pairTuple W))) = 0 := by
    rw [rep.D_comm_D_apply (X p).1 (X p).2 (X p').1 (X p').2]
    simp only [T₁, pairTripleOp_apply]; abel
  have hdouble := pairActEven_double_sum_sub f T₁ T₂ (by omega : q'.val ≤ q.val) W
  have hcomm_op : T₂ ∘ₗ T₁ - T₁ ∘ₗ T₂ = -T₁₂ := by
    have h := pairTripleOp_comm (R := R) (X p) (X p')
    change T₁ ∘ₗ T₂ - T₂ ∘ₗ T₁ = T₁₂ at h
    rw [← neg_sub (T₁ ∘ₗ T₂), h]
  have hneg_act :
      (∑ s : Fin n, if q.val ≤ s.val then pairActEven f T₁₂ s W else 0) +
        (∑ s : Fin n, if q.val ≤ s.val then pairActEven f (T₂ ∘ₗ T₁ - T₁ ∘ₗ T₂) s W else 0) =
        0 := by
    rw [hcomm_op, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs
    · have hz := pairActEven_add_op f T₁₂ (-T₁₂) s W
      rw [add_neg_cancel, pairActEven_zero_op] at hz
      exact hz.symm
    · simp
  simp only [map_sub, map_sum, apply_ite, map_zero]
  calc
    _ = (rep.D (X p).1 (X p).2 (rep.D (X p').1 (X p').2 (f (LieYamagutiCochain.pairTuple W))) -
          rep.D (X p').1 (X p').2 (rep.D (X p).1 (X p).2 (f (LieYamagutiCochain.pairTuple W))) -
          (rep.D (T₁ (X p').1) (X p').2 (f (LieYamagutiCochain.pairTuple W)) +
            rep.D (X p').1 (T₁ (X p').2) (f (LieYamagutiCochain.pairTuple W)))) +
        ((∑ x : Fin n, if q.val ≤ x.val then pairActEven f T₁₂ x W else 0) +
          ((∑ r : Fin n, if q'.val ≤ r.val then ∑ s : Fin n, if q.val ≤ s.val then
              pairActEven f T₂ s (Function.update W r (T₁ (W r).1, (W r).2)) +
                pairActEven f T₂ s (Function.update W r ((W r).1, T₁ (W r).2))
              else 0 else 0) -
            (∑ s : Fin n, if q.val ≤ s.val then ∑ r : Fin n, if q'.val ≤ r.val then
              pairActEven f T₁ r (Function.update W s (T₂ (W s).1, (W s).2)) +
                pairActEven f T₁ r (Function.update W s ((W s).1, T₂ (W s).2))
              else 0 else 0))) := by abel
    _ = 0 := by rw [hcomm_D, hdouble, hneg_act, add_zero]

omit [LieYamagutiAlgebra R L] in
private lemma ext_pairOddTuple {n : ℕ}
    {f g : LieYamagutiCochain R L V (2 * (n + 1) + 3)}
    (h : ∀ (X : Fin (n + 2) → L × L) (z : L),
      f (LieYamagutiCochain.pairOddTuple X z) = g (LieYamagutiCochain.pairOddTuple X z)) :
    f = g := by
  ext x
  rw [← LieYamagutiCochain.pairOddTuple_init_last (n := n + 2) x]
  exact h _ _

private lemma pairDerivOdd_comm_of_le (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) :
    pairDerivOdd rep p (pairDerivOdd rep q g) =
      pairDerivOdd rep (p.succAbove q) (pairDerivOdd rep (q.predAbove p) g) := by
  apply ext_pairOddTuple
  intro X z
  set p' := p.succAbove q
  set q' := q.predAbove p
  let W := Fin.removeNth q (Fin.removeNth p X)
  have hW₀ : Fin.removeNth q (Fin.removeNth p X) = W := rfl
  have hW : Fin.removeNth q' (Fin.removeNth p' X) = W :=
    (Fin.removeNth_removeNth_eq_swap X q p).symm
  have hXp' : Fin.removeNth p X q = X p' := rfl
  have hXp : Fin.removeNth p' X q' = X p := by
    change X (p'.succAbove q') = X p
    rw [Fin.succAbove_succAbove_predAbove p q]
  have hpq_val : p.val ≤ q.val := hpq
  have hq'_val : q'.val = p.val := fin_predAbove_val_of_le hpq
  have hp'_val : p'.val = q.val + 1 := fin_succAbove_val_of_le hpq
  have hnot : ¬p'.val ≤ q'.val := by omega
  apply eq_of_sub_eq_zero
  simp only [pairDerivOdd_pairOddTuple]
  rw [hW₀, hW, hXp', hXp]
  rw [fin_sum_filter_ge_succAbove p.val q, fin_sum_filter_ge_succAbove p'.val q']
  simp only [hpq_val, ↓reduceIte, hnot, zero_add]
  rw [pairActOdd_pairDerivOdd_self, hXp', hW₀]
  simp only [pairActOdd_pairDerivOdd_succAbove, hW₀, hW, hXp', hXp]
  have hfilt1 : ∀ s : Fin n, (p.val ≤ (q.succAbove s).val) ↔ (q'.val ≤ s.val) := fun s ↦ by
    rw [hq'_val]; exact fin_le_succAbove_iff_of_le hpq s
  have hfilt2 : ∀ s : Fin n, (p'.val ≤ (q'.succAbove s).val) ↔ (q.val ≤ s.val) := fun s ↦
    fin_succ_le_predAbove_succAbove_iff hpq s
  simp_rw [hfilt1, hfilt2, Finset.sum_filter]
  have hsplit3 : ∀ (P : Fin n → Prop) [DecidablePred P] (A B C : Fin n → V),
      (∑ s : Fin n, if P s then (A s - B s - C s) else 0) =
        (∑ s : Fin n, if P s then A s else 0) -
          (∑ s : Fin n, if P s then B s else 0) -
          ∑ s : Fin n, if P s then C s else 0 := fun P _ A B C ↦ by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> abel
  simp_rw [hsplit3]
  set T₁ := pairTripleOp R (X p)
  set T₂ := pairTripleOp R (X p')
  set T₁₂ := pairTripleOp R (T₁ (X p').1, (X p').2) + pairTripleOp R ((X p').1, T₁ (X p').2)
  have hcomm_D :
      rep.D (X p).1 (X p).2 (rep.D (X p').1 (X p').2 (g (LieYamagutiCochain.pairOddTuple W z))) -
        rep.D (X p').1 (X p').2 (rep.D (X p).1 (X p).2
          (g (LieYamagutiCochain.pairOddTuple W z))) -
        (rep.D (T₁ (X p').1) (X p').2 (g (LieYamagutiCochain.pairOddTuple W z)) +
          rep.D (X p').1 (T₁ (X p').2) (g (LieYamagutiCochain.pairOddTuple W z))) = 0 := by
    rw [rep.D_comm_D_apply (X p).1 (X p).2 (X p').1 (X p').2]
    simp only [T₁, pairTripleOp_apply]; abel
  have hcomm_z :
      g (LieYamagutiCochain.pairOddTuple W (T₁₂ z)) +
        g (LieYamagutiCochain.pairOddTuple W (T₂ (T₁ z))) -
        g (LieYamagutiCochain.pairOddTuple W (T₁ (T₂ z))) = 0 := by
    rw [← g.map_pairOddTuple_update_add_last, ← g.map_pairOddTuple_update_sub_last]
    have h0 : T₁₂ z + T₂ (T₁ z) - T₁ (T₂ z) = 0 := by
      have hc := LinearMap.congr_fun (pairTripleOp_comm (R := R) (X p) (X p')) z
      change (T₁ (T₂ z) - T₂ (T₁ z)) = T₁₂ z at hc
      rw [← hc]; abel
    rw [h0]
    exact g.map_coord_zero (Fin.last (2 * n)) (by simp)
  have hdouble := pairActOdd_double_sum_sub g T₁ T₂ (by omega : q'.val ≤ q.val) W z
  have hcomm_op : T₂ ∘ₗ T₁ - T₁ ∘ₗ T₂ = -T₁₂ := by
    have h := pairTripleOp_comm (R := R) (X p) (X p')
    change T₁ ∘ₗ T₂ - T₂ ∘ₗ T₁ = T₁₂ at h
    rw [← neg_sub (T₁ ∘ₗ T₂), h]
  have hneg_act :
      (∑ s : Fin n, if q.val ≤ s.val then pairActOdd g T₁₂ s W z else 0) +
        (∑ s : Fin n, if q.val ≤ s.val then pairActOdd g (T₂ ∘ₗ T₁ - T₁ ∘ₗ T₂) s W z else 0) =
        0 := by
    rw [hcomm_op, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs
    · have hz := pairActOdd_add_op g T₁₂ (-T₁₂) s W z
      rw [add_neg_cancel, pairActOdd_zero_op] at hz
      exact hz.symm
    · simp
  simp only [map_sub, map_sum, apply_ite, map_zero]
  calc
    _ = (rep.D (X p).1 (X p).2 (rep.D (X p').1 (X p').2
            (g (LieYamagutiCochain.pairOddTuple W z))) -
          rep.D (X p').1 (X p').2 (rep.D (X p).1 (X p).2
            (g (LieYamagutiCochain.pairOddTuple W z))) -
          (rep.D (T₁ (X p').1) (X p').2 (g (LieYamagutiCochain.pairOddTuple W z)) +
            rep.D (X p').1 (T₁ (X p').2) (g (LieYamagutiCochain.pairOddTuple W z)))) +
        (g (LieYamagutiCochain.pairOddTuple W (T₁₂ z)) +
          g (LieYamagutiCochain.pairOddTuple W (T₂ (T₁ z))) -
          g (LieYamagutiCochain.pairOddTuple W (T₁ (T₂ z)))) +
        ((∑ x : Fin n, if q.val ≤ x.val then pairActOdd g T₁₂ x W z else 0) +
          ((∑ r : Fin n, if q'.val ≤ r.val then ∑ s : Fin n, if q.val ≤ s.val then
              pairActOdd g T₂ s (Function.update W r (T₁ (W r).1, (W r).2)) z +
                pairActOdd g T₂ s (Function.update W r ((W r).1, T₁ (W r).2)) z
              else 0 else 0) -
            (∑ s : Fin n, if q.val ≤ s.val then ∑ r : Fin n, if q'.val ≤ r.val then
              pairActOdd g T₁ r (Function.update W s (T₂ (W s).1, (W s).2)) z +
                pairActOdd g T₁ r (Function.update W s ((W s).1, T₂ (W s).2)) z
              else 0 else 0))) := by abel
    _ = 0 := by rw [hcomm_D, hcomm_z, hdouble, hneg_act, add_zero, add_zero]

private lemma deltaEvenSum_comp_deltaEvenSum (rep : LieYamagutiRep R L V) {n : ℕ}
    (f : LieYamagutiCochain R L V (2 * n)) :
    deltaEvenSum rep (n := n + 1) (deltaEvenSum rep f) = 0 := by
  cases n with
  | zero => simp [deltaEvenSum]
  | succ m =>
    simp only [deltaEvenSum_eq_sum, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply fin_involution_sum_zero (n := m)
    intro p q hpq
    have hcomm := pairDerivEven_comm_of_le rep f
      (show p.castSucc ≤ q.castSucc.castSucc from Fin.castSucc_le_castSucc_iff.mpr hpq)
    rw [Fin.castSucc_succAbove_castSucc, Fin.castSucc_predAbove_castSucc] at hcomm
    have hsign :
        (-1 : R) ^ ((m + 1 + 1) + p.val) * (-1 : R) ^ ((m + 1) + q.val) +
          (-1 : R) ^ ((m + 1 + 1) + (p.succAbove q).val) *
            (-1 : R) ^ ((m + 1) + (q.predAbove p).val) = 0 := by
      have h1 : ∀ a b : ℕ, (-1 : R) ^ ((m + 1 + 1) + a) * (-1 : R) ^ ((m + 1) + b) =
          (-1 : R) ^ ((m + 1) + a) * (-1 : R) ^ (m + b) := fun a b ↦ by
        rw [show (m + 1 + 1) + a = ((m + 1) + a) + 1 by omega,
          show (m + 1) + b = (m + b) + 1 by omega, pow_succ, pow_succ]
        ring
      rw [h1, h1]
      exact neg_one_pow_pair_zero hpq
    rw [← hcomm, mul_comm ((-1 : R) ^ ((m + 1) + q.val)),
      mul_comm ((-1 : R) ^ ((m + 1) + (q.predAbove p).val)), ← add_smul, hsign, zero_smul]

private lemma deltaOddSum_comp_deltaOddSum (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) :
    deltaOddSum rep (n := n + 1) (deltaOddSum rep g) = 0 := by
  simp only [deltaOddSum_eq_sum, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply fin_involution_sum_zero (n := n)
  intro p q hpq
  rw [← pairDerivOdd_comm_of_le rep g hpq, mul_comm ((-1 : R) ^ (n + q.val)),
    mul_comm ((-1 : R) ^ (n + (q.predAbove p).val)), ← add_smul, neg_one_pow_pair_zero hpq,
    zero_smul]

private lemma pairDerivOdd_tailBII (rep : LieYamagutiRep R L V) {n : ℕ}
    (k : Fin (n + 1)) (g : LieYamagutiCochain R L V (2 * n + 1)) :
    pairDerivOdd rep k.castSucc (tailBII rep g) = tailBII rep (pairDerivOdd rep k g) := by
  apply ext_pairOddTuple
  intro X z
  have hXinit : (Fin.init X) k = X k.castSucc := rfl
  simp only [pairDerivOdd_pairOddTuple, tailBII_pairOddTuple, fin_removeNth_castSucc_last,
    fin_init_removeNth_castSucc, hXinit]
  have hsum :
      (∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ k.castSucc.val ≤ r.val),
          pairActOdd (tailBII rep g) (pairTripleOp R (X k.castSucc)) r
            (Fin.removeNth k.castSucc X) z) =
        pairActOdd (tailBII rep g) (pairTripleOp R (X k.castSucc)) (Fin.last n)
            (Fin.removeNth k.castSucc X) z +
          ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ k.val ≤ s.val),
            (rep.theta (X (Fin.last (n + 1))).2 z
                (pairActOdd g (pairTripleOp R (X k.castSucc)) s
                  (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).1) -
              rep.theta (X (Fin.last (n + 1))).1 z
                (pairActOdd g (pairTripleOp R (X k.castSucc)) s
                  (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).2)) := by
    rw [Finset.sum_filter, Fin.sum_univ_castSucc, add_comm]
    have hkle : k.castSucc.val ≤ (Fin.last n : Fin (n + 1)).val := by
      simp only [Fin.val_castSucc, Fin.val_last]; omega
    simp only [hkle, ↓reduceIte]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Fin.val_castSucc]
    split_ifs with hks
    · simp only [pairActOdd_def, tailBII_pairOddTuple, fin_init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_ne_last s).symm, fin_removeNth_castSucc_last,
        fin_init_removeNth_castSucc, fin_removeNth_castSucc_castSucc, map_add]
      abel
    · rfl
  rw [hsum]
  have hlast_act :
      pairActOdd (tailBII rep g) (pairTripleOp R (X k.castSucc)) (Fin.last n)
          (Fin.removeNth k.castSucc X) z =
        (rep.theta (X (Fin.last (n + 1))).2 z
            (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X))
              (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).1))) -
          rep.theta (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).1) z
            (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X))
              (X (Fin.last (n + 1))).2))) +
        (rep.theta (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).2) z
            (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X))
              (X (Fin.last (n + 1))).1)) -
          rep.theta (X (Fin.last (n + 1))).1 z
            (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X))
              (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).2)))) := by
    simp only [pairActOdd_def, tailBII_pairOddTuple, fin_init_update_last, Function.update_self,
      fin_removeNth_castSucc_last, fin_init_removeNth_castSucc]
  rw [hlast_act]
  have hax6₁ := rep.ax_six_apply (X k.castSucc).1 (X k.castSucc).2 (X (Fin.last (n + 1))).2 z
    (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).1))
  have hax6₂ := rep.ax_six_apply (X k.castSucc).1 (X k.castSucc).2 (X (Fin.last (n + 1))).1 z
    (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).2))
  simp only [pairTripleOp_apply] at hax6₁ hax6₂ ⊢
  simp only [map_sub, map_sum, Finset.sum_sub_distrib]
  rw [hax6₁, hax6₂]
  abel

private lemma tailBII_tailBII_add_pairDerivOdd_last (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) :
    tailBII rep (n := n + 1) (tailBII rep g) +
      pairDerivOdd rep (Fin.last (n + 1)) (tailBII rep g) = 0 := by
  apply ext_pairOddTuple
  intro X c
  have hfilter :
      Finset.univ.filter (fun r : Fin (n + 1) ↦ (Fin.last (n + 1) : Fin (n + 2)).val ≤ r.val) =
        ∅ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      Fin.val_last, not_le]
    exact r.isLt
  simp only [LieYamagutiCochain.add_apply, LieYamagutiCochain.zero_apply, tailBII_pairOddTuple,
    pairDerivOdd_pairOddTuple, Fin.removeNth_last, hfilter, Finset.sum_empty, sub_zero,
    pairTripleOp_apply]
  have h1 : (Fin.init X) (Fin.last n) = X (Fin.last n).castSucc := rfl
  rw [h1]
  have hax7₁ := rep.ax_seven_apply (X (Fin.last n).castSucc).2 (X (Fin.last (n + 1))).1
    (X (Fin.last (n + 1))).2 c
    (g (LieYamagutiCochain.pairOddTuple (Fin.init (Fin.init X)) (X (Fin.last n).castSucc).1))
  have hax7₂ := rep.ax_seven_apply (X (Fin.last n).castSucc).1 (X (Fin.last (n + 1))).1
    (X (Fin.last (n + 1))).2 c
    (g (LieYamagutiCochain.pairOddTuple (Fin.init (Fin.init X)) (X (Fin.last n).castSucc).2))
  simp only [map_sub]
  rw [hax7₁, hax7₂]
  abel

private lemma deltaII_comp_deltaII (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) :
    deltaII rep (n := n + 1) (deltaII rep g) = 0 := by
  simp only [deltaII, LinearMap.add_apply, map_add]
  have h1 :
      deltaOddSum rep (n := n + 1) (tailBII rep g) =
        pairDerivOdd rep (Fin.last (n + 1)) (tailBII rep g) -
          ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) •
            pairDerivOdd rep k.castSucc (tailBII rep g) := by
    rw [deltaOddSum_eq_sum, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    have hlast : (-1 : R) ^ ((n + 1) + (n + 1)) = 1 := by
      have h2 : (n + 1) + (n + 1) = 2 * (n + 1) := by omega
      rw [h2, pow_mul, neg_one_sq, one_pow]
    have hpow : ∀ k : Fin (n + 1),
        ((-1 : R) ^ ((n + 1) + k.val)) • pairDerivOdd rep k.castSucc (tailBII rep g) =
          -((-1 : R) ^ (n + k.val) • pairDerivOdd rep k.castSucc (tailBII rep g)) := fun k ↦ by
      rw [show (n + 1) + k.val = (n + k.val) + 1 by omega, pow_succ, mul_neg_one, neg_smul]
    simp only [hpow, Finset.sum_neg_distrib, hlast, one_smul]
    abel
  have h2 :
      tailBII rep (n := n + 1) (deltaOddSum rep g) =
        ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) •
          pairDerivOdd rep k.castSucc (tailBII rep g) := by
    simp only [deltaOddSum_eq_sum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pairDerivOdd_tailBII]
  rw [h1, h2, deltaOddSum_comp_deltaOddSum, add_zero]
  calc
    _ = tailBII rep (n := n + 1) (tailBII rep g) +
          pairDerivOdd rep (Fin.last (n + 1)) (tailBII rep g) := by abel
    _ = 0 := tailBII_tailBII_add_pairDerivOdd_last rep g

private lemma pairDerivEven_tailBI (rep : LieYamagutiRep R L V) {n : ℕ}
    (k : Fin (n + 1)) (g : LieYamagutiCochain R L V (2 * n + 1)) :
    pairDerivEven rep k.castSucc (tailBI rep g) = tailBI rep (pairDerivOdd rep k g) := by
  ext x
  have hx : x = LieYamagutiCochain.pairTuple (LieYamagutiCochain.tuplePairs (n := n + 2) x) :=
    (LieYamagutiCochain.pairTuple_tuplePairs (n := n + 2) x).symm
  rw [hx]
  set X := LieYamagutiCochain.tuplePairs (n := n + 2) x
  have hXinit : (Fin.init X) k = X k.castSucc := rfl
  simp only [pairDerivEven_pairTuple, tailBI_pairTuple, fin_removeNth_castSucc_last,
    fin_init_removeNth_castSucc, pairDerivOdd_pairOddTuple, hXinit]
  have hsum :
      (∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ k.castSucc.val ≤ r.val),
          pairActEven (tailBI rep g) (pairTripleOp R (X k.castSucc)) r
            (Fin.removeNth k.castSucc X)) =
        pairActEven (tailBI rep g) (pairTripleOp R (X k.castSucc)) (Fin.last n)
            (Fin.removeNth k.castSucc X) +
          ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ k.val ≤ s.val),
            (rep.rho (X (Fin.last (n + 1))).1
                (pairActOdd g (pairTripleOp R (X k.castSucc)) s
                  (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).2) -
              rep.rho (X (Fin.last (n + 1))).2
                (pairActOdd g (pairTripleOp R (X k.castSucc)) s
                  (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).1) -
              pairActOdd g (pairTripleOp R (X k.castSucc)) s
                (Fin.removeNth k (Fin.init X))
                (LieYamagutiAlgebra.bracket (R := R)
                  (X (Fin.last (n + 1))).1 (X (Fin.last (n + 1))).2)) := by
    rw [Finset.sum_filter, Fin.sum_univ_castSucc, add_comm]
    have hkle : k.castSucc.val ≤ (Fin.last n : Fin (n + 1)).val := by
      simp only [Fin.val_castSucc, Fin.val_last]; omega
    simp only [hkle, ↓reduceIte]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Fin.val_castSucc]
    split_ifs with hks
    · simp only [pairActEven_def, tailBI_pairTuple, fin_init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_ne_last s).symm, fin_removeNth_castSucc_last,
        fin_init_removeNth_castSucc, fin_removeNth_castSucc_castSucc, pairActOdd_def, map_add]
      abel
    · rfl
  rw [hsum]
  have hlast_act :
      pairActEven (tailBI rep g) (pairTripleOp R (X k.castSucc)) (Fin.last n)
          (Fin.removeNth k.castSucc X) =
        (rep.rho (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).1)
            (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X))
              (X (Fin.last (n + 1))).2)) -
          rep.rho (X (Fin.last (n + 1))).2
            (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X))
              (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).1))) -
          g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X))
            (LieYamagutiAlgebra.bracket (R := R)
              (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).1)
              (X (Fin.last (n + 1))).2))) +
        (rep.rho (X (Fin.last (n + 1))).1
            (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X))
              (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).2))) -
          rep.rho (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).2)
            (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X))
              (X (Fin.last (n + 1))).1)) -
          g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X))
            (LieYamagutiAlgebra.bracket (R := R) (X (Fin.last (n + 1))).1
              (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).2)))) := by
    simp only [pairActEven_def, tailBI_pairTuple, fin_init_update_last, Function.update_self,
      fin_removeNth_castSucc_last, fin_init_removeNth_castSucc]
  rw [hlast_act]
  have hax4₁ := rep.ax_four_apply (X k.castSucc).1 (X k.castSucc).2 (X (Fin.last (n + 1))).1
    (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).2))
  have hax4₂ := rep.ax_four_apply (X k.castSucc).1 (X k.castSucc).2 (X (Fin.last (n + 1))).2
    (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).1))
  have htb :
      LieYamagutiAlgebra.triple (R := R) (X k.castSucc).1 (X k.castSucc).2
          (LieYamagutiAlgebra.bracket (R := R) (X (Fin.last (n + 1))).1 (X (Fin.last (n + 1))).2) =
        LieYamagutiAlgebra.bracket (R := R)
            (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).1) (X (Fin.last (n + 1))).2 +
          LieYamagutiAlgebra.bracket (R := R) (X (Fin.last (n + 1))).1
            (pairTripleOp R (X k.castSucc) (X (Fin.last (n + 1))).2) :=
    LieYamagutiAlgebra.triple_bracket (X k.castSucc).1 (X k.castSucc).2
      (X (Fin.last (n + 1))).1 (X (Fin.last (n + 1))).2
  simp only [pairTripleOp_apply] at hax4₁ hax4₂ htb ⊢
  simp only [map_sub, map_sum, Finset.sum_sub_distrib]
  rw [hax4₁, hax4₂, htb, g.map_pairOddTuple_update_add_last]
  abel

private lemma tailBI_tailBII (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) :
    tailBI rep (n := n + 1) (tailBII rep g) = 0 := by
  ext x
  have hx : x = LieYamagutiCochain.pairTuple (LieYamagutiCochain.tuplePairs (n := n + 2) x) :=
    (LieYamagutiCochain.pairTuple_tuplePairs (n := n + 2) x).symm
  rw [hx]
  set X := LieYamagutiCochain.tuplePairs (n := n + 2) x
  simp only [LieYamagutiCochain.zero_apply, tailBI_pairTuple, tailBII_pairOddTuple]
  have h1 : (Fin.init X) (Fin.last n) = X (Fin.last n).castSucc := rfl
  rw [h1]
  have hax5₁ := rep.ax_five_apply (X (Fin.last n).castSucc).2 (X (Fin.last (n + 1))).1
    (X (Fin.last (n + 1))).2
    (g (LieYamagutiCochain.pairOddTuple (Fin.init (Fin.init X)) (X (Fin.last n).castSucc).1))
  have hax5₂ := rep.ax_five_apply (X (Fin.last n).castSucc).1 (X (Fin.last (n + 1))).1
    (X (Fin.last (n + 1))).2
    (g (LieYamagutiCochain.pairOddTuple (Fin.init (Fin.init X)) (X (Fin.last n).castSucc).2))
  simp only [map_sub]
  rw [hax5₁, hax5₂]
  abel

private lemma deltaI_comp_delta (rep : LieYamagutiRep R L V) {n : ℕ}
    (fg : LieYamagutiPairedCochain R L V n) :
    deltaI rep (n := n + 1) (delta rep fg) = 0 := by
  rw [deltaI_eq, delta_fst, delta_snd, deltaI_eq, deltaII_eq, map_add, map_add]
  have h1 :
      deltaEvenSum rep (n := n + 1) (tailBI rep fg.2) =
        -∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) •
          pairDerivEven rep k.castSucc (tailBI rep fg.2) := by
    simp only [deltaEvenSum, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (-1 : R) ^ ((n + 1) + k.val) = -((-1 : R) ^ (n + k.val)) := by
      have he : (n + 1) + k.val = (n + k.val) + 1 := by omega
      rw [he, pow_succ]; ring
    rw [hpow, neg_smul]
  have h2 :
      tailBI rep (n := n + 1) (deltaOddSum rep fg.2) =
        ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) •
          pairDerivEven rep k.castSucc (tailBI rep fg.2) := by
    simp only [deltaOddSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pairDerivEven_tailBI]
  rw [deltaEvenSum_comp_deltaEvenSum, h1, tailBI_tailBII, h2]
  abel

/-- Yamaguti's fundamental cochain complex identity `δ(δ(f, g)) = (0, 0)` in all degrees
`(2n, 2n+1)`. -/
theorem delta_comp_delta (rep : LieYamagutiRep R L V) {n : ℕ}
    (fg : LieYamagutiPairedCochain R L V n) :
    delta rep (n := n + 1) (delta rep fg) = 0 :=
  Prod.ext (deltaI_comp_delta rep fg) (deltaII_comp_deltaII rep fg.2)

/-- Degree-`1 → (2, 3) → (4, 5)` coboundary square-zero identity `δ(δ(f, f)) = (0, 0)`. -/
theorem delta_comp_deltaOne (rep : LieYamagutiRep R L V) (d : LieYamagutiDiagCochain R L V) :
    delta rep (n := 1) (deltaOne rep d) = 0 := by
  have h0 : delta rep (n := 0 + 1) (delta rep (n := 0) (0, d.toCochain)) = 0 :=
    delta_comp_delta rep (n := 0) (0, d.toCochain)
  have h1 : deltaOne rep d = delta rep (n := 0) (0, d.toCochain) := deltaOne_eq_delta rep d
  ext x
  · have := congrArg (fun p ↦ p.1 x) h0
    simpa [h1] using this
  · have := congrArg (fun p ↦ p.2 x) h0
    simpa [h1] using this

end DeltaSqZero

end LieYamagutiRep

end PaperLib
