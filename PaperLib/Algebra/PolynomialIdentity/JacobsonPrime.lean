module

public import PaperLib.Algebra.PolynomialIdentity.Multilinearization
public import PaperLib.RingTheory.OreLocalization.CentralSubmonoid
public import PaperLib.RingTheory.TwoSidedIdeal.Prime

import PaperLib.RingTheory.OreLocalization.NormalElement
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Levitzki's Nil-Ideal Lemma, Prime Extensions, and Polynomial Jacobson Vanishing

This module establishes the noncommutative prime-ring and Jacobson-radical prerequisites for
Rowen's central ideal intersection theorem over associative unital rings:

1. **Levitzki's nil-ideal vanishing lemma**: in a prime `K`-algebra `C` over a field `K`
   satisfying a nonzero homogeneous multilinear polynomial identity (or `[Algebra.IsPI K C]`),
   every nil two-sided ideal vanishes
   (`TwoSidedIdeal.eq_bot_of_isNil_of_satisfiesPoly_multilinear`,
   `TwoSidedIdeal.eq_bot_of_isNil_of_isPI`).
2. **Primality permanence under polynomial, Laurent, and central regular Ore extensions**:
   `Polynomial.isPrimeRing`, `LaurentPolynomial.isPrimeRing`, and
   `OreLocalization.isPrimeRing_of_isCentralSubmonoid`.
3. **Amitsur's polynomial Jacobson radical vanishing**: multilinear polynomial satisfaction lifts
   from `A` to `LaurentPolynomial A` and `A[X]`, forcing
   `Ring.jacobson (LaurentPolynomial A)[X] = ⊥` whenever `A` is a prime multilinear `PI`-algebra
   over a field `K` (`Ring.jacobson_polynomial_laurent_eq_bot`,
   `Ring.jacobson_polynomial_laurent_eq_bot_of_isPI`).

## Main declarations

- `TwoSidedIdeal.eq_bot_of_isNil_of_satisfiesPoly_multilinear`,
  `TwoSidedIdeal.eq_bot_of_isNil_of_isPI`, `Polynomial.isPrimeRing`,
  `LaurentPolynomial.isPrimeRing`, `OreLocalization.isPrimeRing_of_isCentralSubmonoid`.
- `Algebra.SatisfiesPoly.laurentPolynomial_of_multilinear`,
  `Algebra.SatisfiesPoly.polynomial_of_multilinear`, `Ring.jacobson_polynomial_laurent_eq_bot`,
  `Ring.jacobson_polynomial_laurent_eq_bot_of_isPI`.
-/

public section

open scoped TensorProduct Polynomial

/-! ### 1. Levitzki's Nil-Ideal Vanishing Lemma for Prime Multilinear PI-Algebras -/

section LevitzkiNilPrime

private def iterMul {B : Type*} [Mul B] (x : B) : ℕ → B
  | 0 => x
  | k + 1 => iterMul x k * x

private lemma iterMul_mul_iterMul {B : Type*} [Semigroup B] (x : B) (p : ℕ) :
    ∀ q : ℕ, iterMul x p * iterMul x q = iterMul x (p + q + 1)
  | 0 => rfl
  | q + 1 => by
    change iterMul x p * (iterMul x q * x) = iterMul x (p + q + 1) * x
    rw [← mul_assoc, iterMul_mul_iterMul x p q]

private lemma iterMul_eq_zero_of_le {B : Type*} [NonUnitalRing B] {x : B} {k : ℕ}
    (hk : iterMul x k = 0) {m : ℕ} (hkm : k ≤ m) : iterMul x m = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction r with
  | zero => simpa using hk
  | succ r ih => change iterMul x (k + r) * x = 0; rw [ih (Nat.le_add_right k r), zero_mul]

private lemma exists_sq_eq_zero_of_iterMul {B : Type*} [NonUnitalRing B] {x₀ : B} (hx₀ : x₀ ≠ 0)
    (hnil : ∃ k : ℕ, iterMul x₀ k = 0) : ∃ a : B, a ≠ 0 ∧ a * a = 0 := by
  classical
  let k₀ := Nat.find hnil; have hk₀ : iterMul x₀ k₀ = 0 := Nat.find_spec hnil
  rcases eq_or_ne k₀ 0 with h0 | hpos
  · exact absurd ((congrArg (iterMul x₀) h0).symm.trans hk₀) hx₀
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    refine ⟨iterMul x₀ r, Nat.find_min hnil (by omega), ?_⟩
    rw [iterMul_mul_iterMul]; exact iterMul_eq_zero_of_le hk₀ (by omega)

private def nonUnitalFinProd {B : Type*} [Mul B] : ∀ {m : ℕ}, (Fin (m + 1) → B) → B
  | 0, f => f 0
  | _ + 1, f => nonUnitalFinProd (fun i ↦ f i.castSucc) * f (Fin.last _)

private lemma nonUnitalFinProd_eq_zero_of_adj {B : Type*} [NonUnitalRing B] :
    ∀ {m : ℕ} (f : Fin (m + 1) → B) (p : Fin (m + 1)) (hp : p.1 + 1 < m + 1),
      f p * f ⟨p.1 + 1, hp⟩ = 0 → nonUnitalFinProd f = 0
  | 0, _, _, hp, _ => by omega
  | m + 1, f, p, hp, hadj => by
    change nonUnitalFinProd (fun i : Fin (m + 1) ↦ f i.castSucc) * f (Fin.last (m + 1)) = 0
    by_cases hlast : p.1 + 1 = m + 1
    · rcases m with _ | m'
      · have hp0 : p = 0 := by simpa using hlast
        change f 0 * f (Fin.last 1) = 0
        rwa [← hp0, show (Fin.last 1 : Fin 2) = ⟨p.1 + 1, hp⟩ from Fin.ext (by simp [hlast])]
      · change (nonUnitalFinProd _ * f (Fin.last (m' + 1)).castSucc) * f (Fin.last (m' + 2)) = 0
        rw [mul_assoc, show (Fin.last (m' + 1)).castSucc = p from Fin.ext (by simp; omega),
          show Fin.last (m' + 2) = ⟨p.1 + 1, hp⟩ from Fin.ext (by simp [hlast]), hadj, mul_zero]
    · have hp' : p.1 + 1 < m + 1 := by omega
      rw [nonUnitalFinProd_eq_zero_of_adj (fun i : Fin (m + 1) ↦ f i.castSucc) ⟨p.1, by omega⟩ hp'
        (by simpa [show (⟨p.1, by omega⟩ : Fin (m + 1)).castSucc = p from Fin.ext rfl,
          show (⟨p.1 + 1, hp'⟩ : Fin (m + 1)).castSucc = ⟨p.1 + 1, hp⟩ from Fin.ext rfl]
          using hadj), zero_mul]

private theorem eq_zero_of_prime_nil_multilinear {K : Type*} [Field K] :
    ∀ (m : ℕ) {B : Type*} [NonUnitalRing B] [Module K B] [IsScalarTower K B B]
      [SMulCommClass K B B],
      (∀ x y : B, (∀ w : B, x * w * y = 0) → x = 0 ∨ y = 0) →
      (∀ x : B, ∃ k : ℕ, iterMul x k = 0) →
      ∀ (c : Equiv.Perm (Fin (m + 1)) → K), c 1 = 1 →
      (∀ v : Fin (m + 1) → B,
        ∑ σ : Equiv.Perm (Fin (m + 1)), c σ • nonUnitalFinProd (v ∘ σ) = 0) →
      ∀ x : B, x = 0 := by
  intro m; induction m with
  | zero =>
    intro B _ _ _ _ _ _ c hc1 hsat x
    have hv := hsat (fun _ ↦ x)
    rwa [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))
      (fun σ _ hσ ↦ absurd (Subsingleton.elim σ 1) hσ)
      (fun h ↦ absurd (Finset.mem_univ _) h), hc1, one_smul] at hv
  | succ m ih =>
    intro B _ _ _ _ hprime hnil c hc1 hsat x₀
    classical
    by_contra hx₀
    obtain ⟨a, ha_ne, ha_sq⟩ := exists_sq_eq_zero_of_iterMul hx₀ (hnil x₀)
    let L : Submodule K B :=
      { carrier := { x : B | ∃ r : B, a * r = x }
        zero_mem' := ⟨0, mul_zero a⟩
        add_mem' := fun ⟨r, hr⟩ ⟨s, hs⟩ ↦ ⟨r + s, by rw [mul_add, hr, hs]⟩
        smul_mem' := fun k _ ⟨r, hr⟩ ↦ ⟨k • r, by rw [mul_smul_comm, hr]⟩ }
    have hL_mul : ∀ x y : L, x.1 * y.1 ∈ L :=
      fun ⟨_, r, hr⟩ y ↦ ⟨r * y.1, by rw [← mul_assoc, hr]⟩
    let N : Submodule K L :=
      { carrier := { x : L | ∀ y : L, x.1 * y.1 = 0 }
        zero_mem' := fun _ ↦ zero_mul _
        add_mem' := fun hx hy z ↦ by rw [Submodule.coe_add, add_mul, hx z, hy z, add_zero]
        smul_mem' := fun k _ hx z ↦ by rw [Submodule.coe_smul, smul_mul_assoc, hx z, smul_zero] }
    let Q := L ⧸ N; let mulL : L → L → L := fun x y ↦ ⟨x.1 * y.1, hL_mul x y⟩
    let mulQ : Q → Q → Q := Quotient.lift₂ (fun x y : L ↦ Submodule.Quotient.mk (mulL x y))
      fun x₁ y₁ x₂ y₂ hx hy ↦ (Submodule.Quotient.eq N).mpr fun z ↦ by
        have hx' : x₁ - x₂ ∈ N := by
          simpa [neg_add_eq_sub, neg_sub] using N.neg_mem (QuotientAddGroup.leftRel_apply.mp hx)
        have hy' : y₁ - y₂ ∈ N := by
          simpa [neg_add_eq_sub, neg_sub] using N.neg_mem (QuotientAddGroup.leftRel_apply.mp hy)
        change (x₁.1 * y₁.1 - x₂.1 * y₂.1) * z.1 = 0
        have hsplit : x₁.1 * y₁.1 - x₂.1 * y₂.1 =
            x₁.1 * (y₁.1 - y₂.1) + (x₁.1 - x₂.1) * y₂.1 := by
          rw [mul_sub, sub_mul, sub_add_sub_cancel]
        have hy'z : (y₁.1 - y₂.1) * z.1 = 0 := hy' z
        rw [hsplit, add_mul, mul_assoc, hy'z, mul_zero, zero_add, mul_assoc]
        exact hx' ⟨y₂.1 * z.1, hL_mul y₂ z⟩
    let _ : NonUnitalRing Q :=
      { (inferInstance : AddCommGroup Q) with
        mul := mulQ
        left_distrib := fun x y z ↦ Quotient.inductionOn₃' x y z fun a₁ a₂ a₃ ↦
          congrArg (Submodule.Quotient.mk (p := N)) (Subtype.ext (mul_add a₁.1 a₂.1 a₃.1))
        right_distrib := fun x y z ↦ Quotient.inductionOn₃' x y z fun a₁ a₂ a₃ ↦
          congrArg (Submodule.Quotient.mk (p := N)) (Subtype.ext (add_mul a₁.1 a₂.1 a₃.1))
        zero_mul := fun x ↦ Quotient.inductionOn' x fun a₁ ↦
          congrArg (Submodule.Quotient.mk (p := N)) (Subtype.ext (zero_mul a₁.1))
        mul_zero := fun x ↦ Quotient.inductionOn' x fun a₁ ↦
          congrArg (Submodule.Quotient.mk (p := N)) (Subtype.ext (mul_zero a₁.1))
        mul_assoc := fun x y z ↦ Quotient.inductionOn₃' x y z fun a₁ a₂ a₃ ↦
          congrArg (Submodule.Quotient.mk (p := N)) (Subtype.ext (mul_assoc a₁.1 a₂.1 a₃.1)) }
    have hmk_mul : ∀ x y : L,
        Submodule.Quotient.mk (p := N) x * Submodule.Quotient.mk (p := N) y =
          Submodule.Quotient.mk (p := N) (mulL x y) := fun _ _ ↦ rfl
    have : IsScalarTower K Q Q := ⟨fun k x y ↦ Quotient.inductionOn₂' x y fun a₁ a₂ ↦ by
      change Submodule.Quotient.mk (mulL (k • a₁) a₂) = k • Submodule.Quotient.mk (mulL a₁ a₂)
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (smul_mul_assoc k a₁.1 a₂.1))⟩
    have : SMulCommClass K Q Q := ⟨fun k x y ↦ Quotient.inductionOn₂' x y fun a₁ a₂ ↦ by
      change k • Submodule.Quotient.mk (mulL a₁ a₂) = Submodule.Quotient.mk (mulL a₁ (k • a₂))
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_smul_comm k a₁.1 a₂.1).symm)⟩
    have hQ_prime : ∀ q₁ q₂ : Q, (∀ u : Q, q₁ * u * q₂ = 0) → q₁ = 0 ∨ q₂ = 0 := by
      intro q₁ q₂ hq
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective N q₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective N q₂
      by_cases hx₁ : x₁ ∈ N
      · exact Or.inl ((Submodule.Quotient.mk_eq_zero N).mpr hx₁)
      · right; refine (Submodule.Quotient.mk_eq_zero N).mpr fun y₂ ↦ ?_
        have hx₁a : x₁.1 * a ≠ 0 := fun h0 ↦
          hx₁ fun ⟨y, r, hr⟩ ↦ by change x₁.1 * y = 0; rw [← hr, ← mul_assoc, h0, zero_mul]
        refine (hprime (x₁.1 * a) (x₂.1 * y₂.1) fun r ↦ ?_).resolve_left hx₁a
        have hu := hq (Submodule.Quotient.mk ⟨a * r, ⟨r, rfl⟩⟩)
        rw [hmk_mul, hmk_mul, Submodule.Quotient.mk_eq_zero] at hu
        simpa only [mulL, mul_assoc] using hu y₂
    have hQ_nil : ∀ q : Q, ∃ k : ℕ, iterMul q k = 0 := fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      obtain ⟨k, hk⟩ := hnil x.1
      have hiter : ∀ j : ℕ, ∃ y : L, y.1 = iterMul x.1 j ∧
          iterMul (Submodule.Quotient.mk (p := N) x) j = Submodule.Quotient.mk (p := N) y := by
        intro j; induction j with
        | zero => exact ⟨x, rfl, rfl⟩
        | succ j ihj =>
          obtain ⟨y, hy1, hy2⟩ := ihj
          exact ⟨mulL y x, by simp [iterMul, mulL, hy1], by simp [iterMul, hy2, hmk_mul]⟩
      obtain ⟨y, hy1, hy2⟩ := hiter k
      exact ⟨k, by rw [hy2, (Submodule.Quotient.mk_eq_zero N).mpr fun z ↦ by simp [hy1, hk]]⟩
    let embPerm : Equiv.Perm (Fin (m + 1)) ↪ Equiv.Perm (Fin (m + 2)) :=
      { toFun := fun τ ↦
          { toFun := Fin.lastCases (Fin.last (m + 1)) (fun i ↦ (τ i).castSucc)
            invFun := Fin.lastCases (Fin.last (m + 1)) (fun i ↦ (τ⁻¹ i).castSucc)
            left_inv := fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j
            right_inv := fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j }
        inj' := fun τ₁ τ₂ h ↦ Equiv.ext fun i ↦ Fin.castSucc_injective _ <| by
          simpa [Fin.lastCases_castSucc] using
            congrArg (fun σ : Equiv.Perm (Fin (m + 2)) ↦ σ i.castSucc) h }
    let c' : Equiv.Perm (Fin (m + 1)) → K := fun τ ↦ c (embPerm τ)
    have hc'1 : c' 1 = 1 := by
      have h1 : embPerm 1 = 1 := Equiv.ext fun j ↦ Fin.lastCases (by simp [embPerm])
        (fun _ ↦ by simp [embPerm]) j
      change c (embPerm 1) = 1; rw [h1, hc1]
    have hQ_sat : ∀ v : Fin (m + 1) → Q,
        ∑ τ : Equiv.Perm (Fin (m + 1)), c' τ • nonUnitalFinProd (v ∘ τ) = 0 := by
      intro v; choose vL hvL using fun i ↦ Submodule.Quotient.mk_surjective N (v i)
      have hprod_mem :
          ∀ {k : ℕ} (u : Fin (k + 1) → L), nonUnitalFinProd (Subtype.val ∘ u) ∈ L := by
        intro k; induction k with
        | zero => intro u; exact (u 0).2
        | succ k ihk => intro u; exact hL_mul ⟨_, ihk (fun i ↦ u i.castSucc)⟩ (u (Fin.last _))
      have hprod_mk : ∀ {k : ℕ} (u : Fin (k + 1) → L),
          nonUnitalFinProd (fun i ↦ Submodule.Quotient.mk (p := N) (u i)) =
            Submodule.Quotient.mk (p := N) ⟨nonUnitalFinProd (Subtype.val ∘ u), hprod_mem u⟩ := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro u
          change nonUnitalFinProd (fun i : Fin (k + 1) ↦
              Submodule.Quotient.mk (p := N) (u i.castSucc)) *
            Submodule.Quotient.mk (p := N) (u (Fin.last (k + 1))) = _
          rw [ihk (fun i ↦ u i.castSucc), hmk_mul]; rfl
      let S_B : B := ∑ τ : Equiv.Perm (Fin (m + 1)),
        c' τ • nonUnitalFinProd (fun i ↦ (vL (τ i)).1)
      have hS_zero : S_B = 0 := by
        refine (hprime S_B a fun b ↦ ?_).resolve_right ha_ne
        let w : Fin (m + 2) → B := Fin.snoc (fun i : Fin (m + 1) ↦ (vL i).1) (b * a)
        have hterm_zero : ∀ σ : Equiv.Perm (Fin (m + 2)),
            σ (Fin.last (m + 1)) ≠ Fin.last (m + 1) → nonUnitalFinProd (w ∘ σ) = 0 := by
          intro σ hne
          let p := σ⁻¹ (Fin.last (m + 1))
          have hp_ne : p ≠ Fin.last (m + 1) :=
            fun hp ↦ hne (by simpa [p] using congrArg σ hp.symm)
          have hp_lt : p.1 + 1 < m + 2 := by
            have hpv : p.1 ≠ m + 1 := fun hv ↦ hp_ne (Fin.ext (by simpa using hv))
            omega
          refine nonUnitalFinProd_eq_zero_of_adj (w ∘ σ) p hp_lt ?_
          have hσp : σ p = Fin.last (m + 1) := Equiv.apply_symm_apply σ _
          have hσp' : σ ⟨p.1 + 1, hp_lt⟩ ≠ Fin.last (m + 1) := fun h ↦
            absurd (congrArg Fin.val (σ.injective (h.trans hσp.symm))) (by dsimp; omega)
          rcases Fin.exists_castSucc_eq.mpr hσp' with ⟨q, hq⟩
          obtain ⟨rq, hrq⟩ := (vL q).2
          change w (σ p) * w (σ ⟨p.1 + 1, hp_lt⟩) = 0
          rw [hσp, ← hq]; dsimp only [w]
          rw [Fin.snoc_last, Fin.snoc_castSucc, ← hrq]
          calc (b * a) * (a * rq) = b * (a * a) * rq := by simp only [mul_assoc]
            _ = 0 := by rw [ha_sq, mul_zero, zero_mul]
        have hfix : ∀ σ : Equiv.Perm (Fin (m + 2)),
            σ (Fin.last (m + 1)) = Fin.last (m + 1) ↔
              ∃ τ : Equiv.Perm (Fin (m + 1)), embPerm τ = σ := by
          intro σ; refine ⟨fun hfix ↦ ?_, ?_⟩
          · let fτ : Fin (m + 1) → Fin (m + 1) := fun i ↦
              ⟨(σ i.castSucc).1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ i.castSucc).2)
                fun hv ↦ i.castSucc_ne_last (σ.injective ((Fin.ext hv).trans hfix.symm))⟩
            have hf_inj : Function.Injective fτ := fun i j hij ↦ by
              have hval : (fτ i).1 = (fτ j).1 := congrArg Fin.val hij
              exact Fin.castSucc_injective _ (σ.injective (Fin.ext hval))
            let τ : Equiv.Perm (Fin (m + 1)) :=
              Equiv.ofBijective fτ (Finite.injective_iff_bijective.mp hf_inj)
            refine ⟨τ, Equiv.ext fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
            · simp [embPerm, hfix]
            · exact Fin.ext (by simp [embPerm, τ, fτ])
          · rintro ⟨τ, rfl⟩; simp [embPerm]
        have heval := hsat w
        have hsum_eq : (∑ σ : Equiv.Perm (Fin (m + 2)), c σ • nonUnitalFinProd (w ∘ σ)) =
            ∑ τ : Equiv.Perm (Fin (m + 1)), c (embPerm τ) • nonUnitalFinProd (w ∘ embPerm τ) := by
          rw [← Finset.sum_map Finset.univ embPerm
            (fun σ ↦ c σ • nonUnitalFinProd (w ∘ σ))]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
          rw [hterm_zero σ fun hf ↦ by
            obtain ⟨τ, rfl⟩ := (hfix σ).mp hf
            exact hnot (Finset.mem_map.mpr ⟨τ, Finset.mem_univ _, rfl⟩), smul_zero]
        have hprod_split : ∀ τ : Equiv.Perm (Fin (m + 1)),
            nonUnitalFinProd (w ∘ embPerm τ) =
              nonUnitalFinProd (fun i ↦ (vL (τ i)).1) * (b * a) := fun τ ↦ by
          change nonUnitalFinProd (fun i : Fin (m + 1) ↦ w (embPerm τ i.castSucc)) *
            w (embPerm τ (Fin.last (m + 1))) = _
          have h1 : (fun i : Fin (m + 1) ↦ w (embPerm τ i.castSucc)) =
              fun i : Fin (m + 1) ↦ (vL (τ i)).1 := funext fun i ↦ by
            simp [embPerm, w]
          rw [h1, (hfix (embPerm τ)).mpr ⟨τ, rfl⟩]; simp [w]
        rw [hsum_eq] at heval
        simp_rw [hprod_split, ← smul_mul_assoc, ← Finset.sum_mul] at heval
        simpa [S_B, c', mul_assoc] using heval
      rw [show v = fun i ↦ Submodule.Quotient.mk (p := N) (vL i) from funext fun i ↦ (hvL i).symm]
      have hterm : ∀ τ : Equiv.Perm (Fin (m + 1)),
          c' τ • nonUnitalFinProd ((fun i ↦ Submodule.Quotient.mk (p := N) (vL i)) ∘ τ) =
            N.mkQ (c' τ • ⟨nonUnitalFinProd (Subtype.val ∘ (vL ∘ τ)), hprod_mem (vL ∘ τ)⟩) :=
        fun τ ↦ by
          change c' τ • nonUnitalFinProd (fun i ↦ Submodule.Quotient.mk (p := N) ((vL ∘ τ) i)) = _
          rw [hprod_mk (vL ∘ τ), ← Submodule.Quotient.mk_smul]; rfl
      simp_rw [hterm]; rw [← map_sum N.mkQ]
      refine (Submodule.Quotient.mk_eq_zero N).mpr fun z ↦ ?_
      have hval : (∑ τ : Equiv.Perm (Fin (m + 1)), c' τ • (⟨nonUnitalFinProd
          (Subtype.val ∘ (vL ∘ τ)), hprod_mem (vL ∘ τ)⟩ : L)).1 = S_B := by
        simp [S_B, Function.comp_def]
      rw [hval, hS_zero, zero_mul]
    obtain ⟨w₁, hw₁⟩ : ∃ w₁ : B, a * w₁ * a ≠ 0 := by
      by_contra! hall; exact ha_ne ((hprime a a hall).elim id id)
    obtain ⟨w₂, hw₂⟩ : ∃ w₂ : B, (a * w₁ * a) * w₂ * a ≠ 0 := by
      by_contra! hall; exact hw₁ ((hprime (a * w₁ * a) a hall).resolve_right ha_ne)
    let u₁ : L := ⟨a * w₁, ⟨w₁, rfl⟩⟩
    have hu₁_not_N : u₁ ∉ N := fun hN ↦ hw₂ <| by
      simpa only [u₁, mul_assoc] using hN ⟨a * (w₂ * a), ⟨w₂ * a, rfl⟩⟩
    exact hu₁_not_N ((Submodule.Quotient.mk_eq_zero N).mp
      (ih hQ_prime hQ_nil c' hc'1 hQ_sat (Submodule.Quotient.mk (p := N) u₁)))

end LevitzkiNilPrime

namespace TwoSidedIdeal

/-- **Levitzki's nil-ideal vanishing lemma** for prime multilinear `PI`-algebras: in a prime
`K`-algebra `C` over a field `K` satisfying `FreeAlgebra.multilinearPoly K c` with `c 1 = 1` and
`1 ≤ d`, every nil two-sided ideal `J` of `C` is zero (`J = ⊥`). -/
theorem eq_bot_of_isNil_of_satisfiesPoly_multilinear {K C : Type*} [Field K] [Ring C]
    [IsPrimeRing C] [Algebra K C] {d : ℕ} (hd : 1 ≤ d) {c : Equiv.Perm (Fin d) → K}
    (hc1 : c 1 = 1) (hsat : Algebra.SatisfiesPoly K C (FreeAlgebra.multilinearPoly K c))
    {J : Ideal C} [J.IsTwoSided] (hnil : ∀ x ∈ J, IsNilpotent x) : J = ⊥ := by
  by_contra hJ_ne
  obtain ⟨x₀, hx₀J, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ_ne
  let B : Submodule K C := J.restrictScalars K
  let _ : NonUnitalRing B :=
    { (inferInstance : AddCommGroup B) with
      mul := fun x y ↦ ⟨x.1 * y.1, J.mul_mem_left x.1 y.2⟩
      left_distrib := fun x y z ↦ Subtype.ext (mul_add x.1 y.1 z.1)
      right_distrib := fun x y z ↦ Subtype.ext (add_mul x.1 y.1 z.1)
      zero_mul := fun x ↦ Subtype.ext (zero_mul x.1)
      mul_zero := fun x ↦ Subtype.ext (mul_zero x.1)
      mul_assoc := fun x y z ↦ Subtype.ext (_root_.mul_assoc x.1 y.1 z.1) }
  have : IsScalarTower K B B := ⟨fun k x y ↦ Subtype.ext (smul_mul_assoc k x.1 y.1)⟩
  have : SMulCommClass K B B := ⟨fun k x y ↦ Subtype.ext (mul_smul_comm k x.1 y.1).symm⟩
  have hprimeB : ∀ x y : B, (∀ w : B, x * w * y = 0) → x = 0 ∨ y = 0 := fun x y hxy ↦ by
    by_cases hy : y = 0
    · exact Or.inr hy
    · left
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : C, y.1 * r₀ * y.1 ≠ 0 := by
        by_contra! hall
        exact hy (Subtype.ext (IsSemiprimeRing.eq_zero_of_forall_mul_self inferInstance hall))
      refine Subtype.ext <| (IsPrimeRing.eq_zero_or_eq_zero inferInstance
        (b := y.1 * r₀ * y.1) fun r ↦ ?_).resolve_right hr₀
      have hw : r * y.1 * r₀ ∈ J := Ideal.IsTwoSided.mul_mem_of_left _ (J.mul_mem_left r y.2)
      have h0 := congrArg Subtype.val (hxy ⟨r * y.1 * r₀, hw⟩)
      change x.1 * (r * y.1 * r₀) * y.1 = 0 at h0
      rw [← h0]; simp only [_root_.mul_assoc]
  have hnilB : ∀ x : B, ∃ k : ℕ, iterMul x k = 0 := fun x ↦ by
    obtain ⟨n, hn⟩ := hnil x.1 x.2
    rcases n with _ | k
    · rw [pow_zero] at hn; refine ⟨0, Subtype.ext ?_⟩
      change x.1 = 0; rw [← mul_one x.1, hn, mul_zero]
    · have hpow : ∀ j : ℕ, (iterMul x j).1 = x.1 ^ (j + 1) := fun j ↦ by
        induction j with
        | zero => simp [iterMul]
        | succ j ihj => exact by rw [pow_succ, ← ihj]; rfl
      exact ⟨k, Subtype.ext (by rw [hpow, hn]; rfl)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hprod_eq : ∀ {k : ℕ} (u : Fin (k + 1) → B),
      (nonUnitalFinProd u).1 = (List.ofFn fun i ↦ (u i).1).prod := by
    intro k; induction k with
    | zero => intro u; simp [nonUnitalFinProd]
    | succ k ihk =>
      intro u; change (nonUnitalFinProd fun i : Fin (k + 1) ↦ u i.castSucc).1 *
        (u (Fin.last (k + 1))).1 = _
      rw [ihk]
      have hsnoc : (List.ofFn fun i : Fin (k + 2) ↦ (u i).1) =
          (List.ofFn fun i : Fin (k + 1) ↦ (u i.castSucc).1) ++ [(u (Fin.last (k + 1))).1] := by
        refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
        rw [List.getElem_ofFn]
        by_cases hlt : i < k + 1
        · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]; rfl
        · obtain rfl : i = k + 1 := by simp at hi₁; omega
          rw [List.getElem_append_right (by simp)]; simp [Fin.last]
      rw [hsnoc, List.prod_append, List.prod_singleton]
  have hsatB : ∀ v : Fin (m + 1) → B,
      ∑ σ : Equiv.Perm (Fin (m + 1)), c σ • nonUnitalFinProd (v ∘ σ) = 0 := by
    intro v; apply Subtype.ext
    have hv := hsat (fun i ↦ (v i).1); rw [FreeAlgebra.lift_multilinearPoly] at hv
    simpa [Submodule.coe_sum, hprod_eq] using hv
  exact hx₀_ne (congrArg Subtype.val
    (eq_zero_of_prime_nil_multilinear m hprimeB hnilB c hc1 hsatB ⟨x₀, hx₀J⟩))

/-- **Levitzki's nil-ideal vanishing lemma** for prime `PI`-algebras over a field `K`: every nil
two-sided ideal `J` of a prime `K`-algebra `C` satisfying `[Algebra.IsPI K C]` vanishes (`J = ⊥`).
-/
theorem eq_bot_of_isNil_of_isPI (K : Type*) {C : Type*} [Field K] [Ring C] [IsPrimeRing C]
    [Algebra K C] [Algebra.IsPI K C] {J : Ideal C} [J.IsTwoSided]
    (hnil : ∀ x ∈ J, IsNilpotent x) : J = ⊥ := by
  obtain ⟨f₀, hf₀_ne, hsat₀⟩ :=
    (Algebra.isPI_iff_exists_ne_zero (K := K) (A := C)).mp inferInstance
  obtain ⟨⟨c, hc1, hsat_ml⟩, _, hnt_deg⟩ :=
    Algebra.exists_multilinear_satisfiesPoly_of_ne_zero hf₀_ne le_rfl hsat₀
  exact eq_bot_of_isNil_of_satisfiesPoly_multilinear (hnt_deg inferInstance).1 hc1 hsat_ml hnil

end TwoSidedIdeal

/-! ### 2. Primality Permanence and Amitsur's Polynomial Jacobson Vanishing -/

section PrimeExtensions

/-- If `R` is a prime unital ring, then `Polynomial R` is a prime ring. -/
theorem Polynomial.isPrimeRing {R : Type*} [Ring R] [IsPrimeRing R] : IsPrimeRing R[X] := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨inferInstance, fun f g hfg ↦ ?_⟩
  by_contra! hne; rcases hne with ⟨hf, hg⟩
  have hlead : ∀ r : R, f.leadingCoeff * r * g.leadingCoeff = 0 := fun r ↦ by
    have h0 := congrArg (fun p : R[X] ↦ p.coeff (f.natDegree + g.natDegree))
      (hfg (Polynomial.C r))
    rw [Polynomial.coeff_zero, Polynomial.coeff_mul,
      Finset.sum_eq_single (f.natDegree, g.natDegree)] at h0
    · rwa [Polynomial.coeff_mul_C, Polynomial.coeff_natDegree, Polynomial.coeff_natDegree] at h0
    · rintro ⟨i, j⟩ hij hpair; rw [Finset.mem_antidiagonal] at hij
      rcases lt_trichotomy i f.natDegree with hlt | rfl | hgt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j), mul_zero]
      · obtain rfl : j = g.natDegree := by omega
        exact absurd rfl hpair
      · rw [Polynomial.coeff_mul_C, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul,
          zero_mul]
    · intro h; simp at h
  rcases IsPrimeRing.eq_zero_or_eq_zero (inferInstance : IsPrimeRing R) hlead with hfl | hgl
  · exact hf (Polynomial.leadingCoeff_eq_zero.mp hfl)
  · exact hg (Polynomial.leadingCoeff_eq_zero.mp hgl)

/-- If `R` is a prime unital ring, then `LaurentPolynomial R` is a prime ring. -/
theorem LaurentPolynomial.isPrimeRing {R : Type*} [Ring R] [IsPrimeRing R] :
    IsPrimeRing (LaurentPolynomial R) := by
  have : IsPrimeRing R[X] := Polynomial.isPrimeRing
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨⟨⟨0, 1, fun h ↦ zero_ne_one (α := R) (by simpa using congrArg (fun p ↦ p.coeff 0) h)⟩⟩,
    fun f g hfg ↦ ?_⟩
  obtain ⟨i, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  obtain ⟨j, q, hq⟩ := LaurentPolynomial.exists_T_pow g
  have hpq : ∀ h : R[X], p * h * q = 0 := fun h ↦ Polynomial.toLaurent_injective <| by
    rw [map_zero, map_mul, map_mul, hp, hq]
    calc f * LaurentPolynomial.T i * h.toLaurent * (g * LaurentPolynomial.T j)
        = (f * (LaurentPolynomial.T i * h.toLaurent) * g) * LaurentPolynomial.T j := by
          simp only [mul_assoc]
      _ = 0 := by rw [hfg _, zero_mul]
  have hcancel : ∀ (x : LaurentPolynomial R) (k : ℤ) (u : R[X]),
      u = 0 → x * LaurentPolynomial.T k = u.toLaurent → x = 0 := fun x k u hu hxk ↦ by
    have hmul : x * LaurentPolynomial.T k * LaurentPolynomial.T (-k) = 0 := by
      rw [hxk, hu, map_zero, zero_mul]
    rwa [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      mul_one] at hmul
  rcases IsPrimeRing.eq_zero_or_eq_zero (inferInstance : IsPrimeRing R[X]) hpq with rfl | rfl
  · exact Or.inl (hcancel f i 0 rfl hp.symm)
  · exact Or.inr (hcancel g j 0 rfl hq.symm)

/-- Central regular Ore localization preserves `IsPrimeRing`. -/
theorem OreLocalization.isPrimeRing_of_isCentralSubmonoid {R : Type*} [Ring R] [IsPrimeRing R]
    {S : Submonoid R} [OreLocalization.OreSet S] (hcent : OreLocalization.IsCentralSubmonoid S)
    (hreg : OreLocalization.IsRegularSubmonoid S) : IsPrimeRing R[S⁻¹] := by
  have h0 : (0 : R) ∉ S := fun h0 ↦
    one_ne_zero ((mem_nonZeroDivisors_iff.mp (hreg h0)).1 1 (zero_mul 1))
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨OreLocalization.nontrivial_iff.mpr h0, fun x y hxy ↦ ?_⟩
  induction x using OreLocalization.ind with | _ r₁ s₁ =>
  induction y using OreLocalization.ind with | _ r₂ s₂ =>
  have h1s₂ : ((1 : R) /ₒ s₂) ∈ Subring.center R[S⁻¹] :=
    OreLocalization.one_oreDiv_mem_center hcent s₂
  have hr : ∀ a : R, r₁ * a * r₂ = 0 := fun a ↦ by
    have hzero := hxy (OreLocalization.numeratorRingHom a)
    have hrew : (r₁ /ₒ s₁) * OreLocalization.numeratorRingHom a * (r₂ /ₒ s₂) =
        ((1 : R) /ₒ s₁) * ((1 : R) /ₒ s₂) * OreLocalization.numeratorRingHom (r₁ * a * r₂) := by
      rw [OreLocalization.oreDiv_eq_inv_mul_numeratorRingHom,
        OreLocalization.oreDiv_eq_inv_mul_numeratorRingHom,
        OreLocalization.coe_inv_numeratorUnit, OreLocalization.coe_inv_numeratorUnit]
      calc ((1 : R) /ₒ s₁) * OreLocalization.numeratorRingHom r₁ *
            OreLocalization.numeratorRingHom a * (((1 : R) /ₒ s₂) *
            OreLocalization.numeratorRingHom r₂)
          = ((1 : R) /ₒ s₁) * ((OreLocalization.numeratorRingHom (r₁ * a) * ((1 : R) /ₒ s₂)) *
            OreLocalization.numeratorRingHom r₂) := by rw [map_mul]; simp only [mul_assoc]
        _ = ((1 : R) /ₒ s₁) * ((1 : R) /ₒ s₂) *
            OreLocalization.numeratorRingHom (r₁ * a * r₂) := by
          rw [Subring.mem_center_iff.mp h1s₂ (OreLocalization.numeratorRingHom (r₁ * a))]
          simp only [map_mul, mul_assoc]
    rw [hrew] at hzero
    have hu₁ : OreLocalization.numeratorRingHom (S := S) (s₁ : R) * ((1 : R) /ₒ s₁) = 1 :=
      (OreLocalization.numeratorUnit s₁).val_inv
    have hu₂ : OreLocalization.numeratorRingHom (S := S) (s₂ : R) * ((1 : R) /ₒ s₂) = 1 :=
      (OreLocalization.numeratorUnit s₂).val_inv
    have hnum0 : OreLocalization.numeratorRingHom (S := S) (r₁ * a * r₂) = 0 := by
      calc OreLocalization.numeratorRingHom (S := S) (r₁ * a * r₂)
          = OreLocalization.numeratorRingHom (S := S) (s₂ : R) *
              (OreLocalization.numeratorRingHom (S := S) (s₁ : R) *
                (((1 : R) /ₒ s₁) * ((1 : R) /ₒ s₂) *
                  OreLocalization.numeratorRingHom (r₁ * a * r₂))) := by
            rw [← mul_assoc (OreLocalization.numeratorRingHom (s₁ : R)),
              ← mul_assoc (OreLocalization.numeratorRingHom (s₁ : R)), hu₁, one_mul,
              ← mul_assoc, hu₂, one_mul]
        _ = 0 := by rw [hzero, mul_zero, mul_zero]
    exact OreLocalization.numeratorHom_inj hreg.le_nonZeroDivisorsLeft
      (hnum0.trans (map_zero OreLocalization.numeratorRingHom).symm)
  rcases IsPrimeRing.eq_zero_or_eq_zero (inferInstance : IsPrimeRing R) hr with rfl | rfl
  · exact Or.inl (OreLocalization.zero_oreDiv' s₁)
  · exact Or.inr (OreLocalization.zero_oreDiv' s₂)

end PrimeExtensions

namespace Algebra

/-- Homogeneous multilinear polynomial identities persist to `LaurentPolynomial A`. -/
theorem SatisfiesPoly.laurentPolynomial_of_multilinear {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {d : ℕ} {c : Equiv.Perm (Fin d) → K}
    (hsat : SatisfiesPoly K A (FreeAlgebra.multilinearPoly K c)) :
    SatisfiesPoly K (LaurentPolynomial A) (FreeAlgebra.multilinearPoly K c) := by
  let iL : LaurentPolynomial K →ₐ[K] LaurentPolynomial A :=
    AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K A)
  let iA : A →ₐ[K] LaurentPolynomial A := { LaurentPolynomial.C with commutes' := fun _ ↦ rfl }
  have hcomm : ∀ (p : LaurentPolynomial K) (a : A), Commute (iL p) (iA a) := fun p a ↦ by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
    | single n k =>
      change Commute (iL (AddMonoidAlgebra.single n k)) (AddMonoidAlgebra.single 0 a)
      rw [AddMonoidAlgebra.mapAlgHom_single, Algebra.ofId_apply]
      change AddMonoidAlgebra.single n (algebraMap K A k) * AddMonoidAlgebra.single 0 a =
        AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single n (algebraMap K A k)
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero,
        zero_add, Algebra.commutes]
  let φ : LaurentPolynomial K ⊗[K] A →ₐ[K] LaurentPolynomial A :=
    Algebra.TensorProduct.lift iL iA hcomm
  have hsurj : Function.Surjective φ := fun f ↦ by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero φ⟩
    | add _ _ hx hy =>
      rcases hx with ⟨x, rfl⟩; rcases hy with ⟨y, rfl⟩; exact ⟨x + y, map_add φ x y⟩
    | single n a =>
      refine ⟨AddMonoidAlgebra.single n (1 : K) ⊗ₜ[K] a, ?_⟩
      change iL (AddMonoidAlgebra.single n (1 : K)) * iA a = AddMonoidAlgebra.single n a
      rw [AddMonoidAlgebra.mapAlgHom_single, map_one]
      change AddMonoidAlgebra.single n (1 : A) * AddMonoidAlgebra.single 0 a = _
      rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  exact (hsat.baseChange_of_multilinear (LaurentPolynomial K)).of_surjective φ hsurj

/-- Homogeneous multilinear polynomial identities persist to `Polynomial B`. -/
theorem SatisfiesPoly.polynomial_of_multilinear {K B : Type*} [Field K] [Ring B] [Algebra K B]
    {d : ℕ} {c : Equiv.Perm (Fin d) → K}
    (hsat : SatisfiesPoly K B (FreeAlgebra.multilinearPoly K c)) :
    SatisfiesPoly K B[X] (FreeAlgebra.multilinearPoly K c) := by
  let iP : K[X] →ₐ[K] B[X] := Polynomial.mapAlg K B
  let iB : B →ₐ[K] B[X] := { Polynomial.C with commutes' := fun _ ↦ rfl }
  have hcomm : ∀ (p : K[X]) (b : B), Commute (iP p) (iB b) := fun p b ↦ by
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
    | monomial n k =>
      change Polynomial.map (algebraMap K B) (Polynomial.monomial n k) * Polynomial.C b =
        Polynomial.C b * Polynomial.map (algebraMap K B) (Polynomial.monomial n k)
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc,
        ((Polynomial.commute_X (Polynomial.C b)).pow_left n).eq, ← mul_assoc, ← mul_assoc,
        ← map_mul, Algebra.commutes, map_mul, mul_assoc]
  let φ : K[X] ⊗[K] B →ₐ[K] B[X] := Algebra.TensorProduct.lift iP iB hcomm
  have hsurj : Function.Surjective φ := fun f ↦
    Polynomial.induction_on' f (by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add φ x y⟩)
      fun n b ↦ ⟨(Polynomial.X ^ n : K[X]) ⊗ₜ[K] b, by
        change (Polynomial.X ^ n : K[X]).map (algebraMap K B) * Polynomial.C b = _
        rw [Polynomial.map_pow, Polynomial.map_X, Polynomial.X_pow_mul,
          Polynomial.C_mul_X_pow_eq_monomial]⟩
  exact (hsat.baseChange_of_multilinear K[X]).of_surjective φ hsurj

end Algebra

section JacobsonPolynomialLaurent

private lemma isNilpotent_of_C_mem_jacobson {B : Type*} [Ring B] {b : B}
    (hb : Polynomial.C b ∈ Ring.jacobson B[X]) : IsNilpotent b := by
  obtain ⟨u, hu⟩ := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hb) (-Polynomial.X)
  let q : B[X] := (u⁻¹ : B[X]ˣ).1
  have hmul : (1 - Polynomial.C b * Polynomial.X) * q = 1 := by
    have hv := u.val_inv; rwa [hu, mul_neg, ← sub_eq_add_neg] at hv
  have hX : Polynomial.C b * Polynomial.X * q = Polynomial.X * (Polynomial.C b * q) := by
    rw [(Polynomial.commute_X (Polynomial.C b)).symm.eq, mul_assoc]
  have hcoeff : ∀ k : ℕ, q.coeff k = b ^ k := fun k ↦ by
    induction k with
    | zero =>
      have hc0 := congrArg (fun p : B[X] ↦ p.coeff 0) hmul
      rw [sub_mul, one_mul, hX] at hc0; simpa using hc0
    | succ k ih =>
      have hck := congrArg (fun p : B[X] ↦ p.coeff (k + 1)) hmul
      rw [sub_mul, one_mul, hX, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), sub_eq_zero, ih, ← pow_succ']
        at hck
      exact hck
  exact ⟨q.natDegree + 1, by
    rw [← hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]⟩

private lemma map_mem_jacobson_ringEquiv {R : Type*} [Ring R] (e : R ≃+* R) {x : R}
    (hx : x ∈ Ring.jacobson R) : e x ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hx ⊢
  intro y; rw [show 1 + y * e x = e (1 + e.symm y * x) by simp [map_add, map_mul]]
  exact (hx (e.symm y)).map e.toRingHom

private lemma comm_T {A : Type*} [Ring A] (b : LaurentPolynomial A) (n : ℤ) :
    b * LaurentPolynomial.T n = LaurentPolynomial.T n * b := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hp hq => rw [add_mul, mul_add, hp, hq]
  | single k a =>
    change AddMonoidAlgebra.single k a * AddMonoidAlgebra.single n (1 : A) =
      AddMonoidAlgebra.single n (1 : A) * AddMonoidAlgebra.single k a
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one,
      one_mul, add_comm]

private lemma coeff_mul_T {A : Type*} [Ring A] (p : LaurentPolynomial A) (n i : ℤ) :
    (p * LaurentPolynomial.T n).coeff i = p.coeff (i - n) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp | add _ _ ha hb => simp [add_mul, ha, hb]
  | single k a =>
    change (AddMonoidAlgebra.single k a * AddMonoidAlgebra.single n (1 : A)).coeff i =
      (AddMonoidAlgebra.single k a : LaurentPolynomial A).coeff (i - n)
    rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have heq : k + n = i ↔ k = i - n := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    simp [heq]

end JacobsonPolynomialLaurent

namespace Ring

/-- **Amitsur's polynomial Jacobson vanishing theorem**: for any prime `K`-algebra `A` over a
field `K` satisfying a nonzero homogeneous multilinear polynomial identity
`FreeAlgebra.multilinearPoly K c` with `c 1 = 1` and `1 ≤ d`, the polynomial ring
`(LaurentPolynomial A)[X]` has zero Jacobson radical. -/
theorem jacobson_polynomial_laurent_eq_bot {K A : Type*} [Field K] [Ring A] [IsPrimeRing A]
    [Algebra K A] {d : ℕ} (hd : 1 ≤ d) {c : Equiv.Perm (Fin d) → K} (hc1 : c 1 = 1)
    (hsat : Algebra.SatisfiesPoly K A (FreeAlgebra.multilinearPoly K c)) :
    Ring.jacobson (LaurentPolynomial A)[X] = ⊥ := by
  classical
  set B := LaurentPolynomial A; have : IsPrimeRing B := LaurentPolynomial.isPrimeRing
  have hsatB := hsat.laurentPolynomial_of_multilinear
  have : Ideal.IsTwoSided (Ring.jacobson B[X]) := ⟨fun {x} y hx ↦
    TauCeti.Ring.mem_jacobson_iff_forall_mem_isPrimitive _ |>.mpr fun P hP ↦
      have := hP.isTwoSided
      Ideal.IsTwoSided.mul_mem_of_left y
        ((TauCeti.Ring.mem_jacobson_iff_forall_mem_isPrimitive _).mp hx P hP)⟩
  let J₀ : Ideal B := (Ring.jacobson B[X]).comap Polynomial.C
  have : J₀.IsTwoSided := ⟨fun {x} y hx ↦ by
    change (Polynomial.C (x * y) : B[X]) ∈ Ring.jacobson B[X]
    rw [map_mul]; exact Ideal.IsTwoSided.mul_mem_of_left _ hx⟩
  have hJ₀_bot : J₀ = ⊥ := TwoSidedIdeal.eq_bot_of_isNil_of_satisfiesPoly_multilinear hd hc1 hsatB
    fun _ hb ↦ isNilpotent_of_C_mem_jacobson hb
  have hC_zero : ∀ b : B, Polynomial.C b ∈ Ring.jacobson B[X] → b = 0 := fun b hb ↦
    Ideal.mem_bot.mp (hJ₀_bot ▸ (hb : b ∈ J₀))
  by_contra hne_bot
  obtain ⟨g₀, hg₀J, hg₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hex : ∃ m : ℕ, ∃ g ∈ Ring.jacobson B[X], g ≠ 0 ∧ g.natDegree = m :=
    ⟨g₀.natDegree, g₀, hg₀J, hg₀_ne, rfl⟩
  let m := Nat.find hex; obtain ⟨g, hgJ, hg_ne, hdeg_g⟩ := Nat.find_spec hex
  have hmin : ∀ h ∈ Ring.jacobson B[X], (∀ j ≥ m, h.coeff j = 0) → h = 0 := fun h hhJ hall ↦ by
    by_contra hh_ne
    refine Nat.find_min hex (Nat.lt_of_le_of_ne
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ hall j hj.le) fun heq ↦ ?_)
      ⟨h, hhJ, hh_ne, rfl⟩
    exact hh_ne (Polynomial.leadingCoeff_eq_zero.mp
      (by rw [Polynomial.leadingCoeff, heq]; exact hall m le_rfl))
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have hgC := Polynomial.eq_C_of_natDegree_eq_zero (hdeg_g.trans (by omega))
    exact hg_ne (hgC.trans (by rw [hC_zero (g.coeff 0) (hgC ▸ hgJ), map_zero]))
  let scaleHom : ∀ n : ℤ, B[X] →+* B[X] := fun n ↦
    Polynomial.eval₂RingHom' Polynomial.C (Polynomial.C (LaurentPolynomial.T n) * Polynomial.X)
      fun b ↦ by
        change Polynomial.C b * (Polynomial.C (LaurentPolynomial.T n) * Polynomial.X) =
          (Polynomial.C (LaurentPolynomial.T n) * Polynomial.X) * Polynomial.C b
        rw [← mul_assoc, ← map_mul, comm_T b n, map_mul, mul_assoc,
          ← (Polynomial.commute_X (Polynomial.C b)).eq, ← mul_assoc]
  have hscale_lr : ∀ n : ℤ, (scaleHom n).comp (scaleHom (-n)) = RingHom.id B[X] := fun n ↦
    Polynomial.ringHom_ext' (RingHom.ext fun b ↦ by simp [scaleHom]) (by
      simp only [scaleHom, RingHom.comp_apply, RingHom.id_apply, Polynomial.eval₂RingHom'_apply,
        Polynomial.eval₂_X, map_mul, Polynomial.eval₂_C]
      rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
        LaurentPolynomial.T_zero, map_one, one_mul])
  let scaleEquiv : B[X] ≃+* B[X] :=
    { scaleHom 1 with
      invFun := scaleHom (-1), right_inv := fun p ↦ DFunLike.congr_fun (hscale_lr 1) p,
      left_inv := fun p ↦ by simpa using DFunLike.congr_fun (hscale_lr (-1)) p }
  let s : B := LaurentPolynomial.T 1
  have hscale_coeff : ∀ (p : B[X]) (j : ℕ), (scaleEquiv p).coeff j = p.coeff j * s ^ j := by
    intro p; refine Polynomial.induction_on' p (fun p₁ p₂ hp₁ hp₂ j ↦ by
      rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp₁, hp₂, add_mul]) fun k b j ↦ ?_
    change (scaleHom 1 (Polynomial.monomial k b)).coeff j = _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hC : scaleHom 1 (Polynomial.C b) = Polynomial.C b := Polynomial.eval₂_C _ _
    have hX : scaleHom 1 Polynomial.X = Polynomial.C s * Polynomial.X := Polynomial.eval₂_X _ _
    rw [hC, hX, (Polynomial.commute_X (Polynomial.C s)).symm.mul_pow, ← map_pow, ← mul_assoc,
      ← map_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hkj : k = j <;> simp [hkj]
  let h₁ : B[X] := scaleEquiv g - g * Polynomial.C (s ^ m)
  have hh₁_coeff : ∀ j : ℕ, h₁.coeff j = g.coeff j * (s ^ j - s ^ m) := fun j ↦ by
    rw [Polynomial.coeff_sub, hscale_coeff, Polynomial.coeff_mul_C, mul_sub]
  have hh₁_zero : h₁ = 0 := hmin h₁
    (sub_mem (map_mem_jacobson_ringEquiv scaleEquiv hgJ) (Ideal.IsTwoSided.mul_mem_of_left _ hgJ))
    fun j hj ↦ by
      rcases eq_or_lt_of_le hj with rfl | hgt
      · rw [hh₁_coeff, sub_self, mul_zero]
      · rw [hh₁_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_g ▸ hgt), zero_mul]
  have hcoeff_lt : ∀ j < m, g.coeff j = 0 := fun j hj ↦ by
    by_contra hbj
    have hmul0 : g.coeff j * (LaurentPolynomial.T (j : ℤ) - LaurentPolynomial.T (m : ℤ)) = 0 := by
      have hc := congrArg (fun p : B[X] ↦ p.coeff j) hh₁_zero
      rw [Polynomial.coeff_zero, hh₁_coeff] at hc
      have hs_pow : ∀ k : ℕ, s ^ k = LaurentPolynomial.T (k : ℤ) := fun k ↦ by
        induction k with | zero => simp | succ k ih =>
          rw [pow_succ, ih, show s = LaurentPolynomial.T 1 from rfl, ← LaurentPolynomial.T_add]
          push_cast; rfl
      rwa [hs_pow, hs_pow] at hc
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℤ, (g.coeff j).coeff i₀ ≠ 0 := by
      by_contra! hall; exact hbj (LaurentPolynomial.ext hall)
    let supp := (g.coeff j).coeff.support
    have hsupp : supp.Nonempty := ⟨i₀, Finsupp.mem_support_iff.mpr hi₀⟩
    let k₀ := supp.max' hsupp
    have hk₀_ne : (g.coeff j).coeff k₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
    have hgt_zero : (g.coeff j).coeff (k₀ + (m : ℤ) - (j : ℤ)) = 0 := by
      by_contra hne; have := Finset.le_max' supp _ (Finsupp.mem_support_iff.mpr hne); omega
    have heval := congrArg (fun b : B ↦ b.coeff (k₀ + (m : ℤ))) hmul0
    rw [mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_mul_T, coeff_mul_T,
      add_sub_cancel_right, hgt_zero, zero_sub, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      neg_eq_zero] at heval
    exact hk₀_ne heval
  have hg_mon : g = Polynomial.C (g.coeff m) * Polynomial.X ^ m := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_); rw [Polynomial.coeff_C_mul_X_pow]
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · rw [hcoeff_lt j hlt, ite_eq_right (Nat.ne_of_lt hlt)]
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_g ▸ hgt), ite_eq_right (Nat.ne_of_gt hgt)]
  let shiftFwd : B[X] →+* B[X] :=
    Polynomial.eval₂RingHom' Polynomial.C (Polynomial.X + 1) fun b ↦
      (Polynomial.commute_X (Polynomial.C b)).symm.add_right (Commute.one_right _)
  let shiftInv : B[X] →+* B[X] :=
    Polynomial.eval₂RingHom' Polynomial.C (Polynomial.X - 1) fun b ↦
      (Polynomial.commute_X (Polynomial.C b)).symm.sub_right (Commute.one_right _)
  have hshift_fi : shiftFwd.comp shiftInv = RingHom.id B[X] :=
    Polynomial.ringHom_ext (fun b ↦ by simp [shiftFwd, shiftInv]) (by simp [shiftFwd, shiftInv])
  have hshift_if : shiftInv.comp shiftFwd = RingHom.id B[X] :=
    Polynomial.ringHom_ext (fun b ↦ by simp [shiftFwd, shiftInv]) (by simp [shiftFwd, shiftInv])
  let shiftEquiv : B[X] ≃+* B[X] :=
    { shiftFwd with
      invFun := shiftInv, left_inv := fun p ↦ DFunLike.congr_fun hshift_if p,
      right_inv := fun p ↦ DFunLike.congr_fun hshift_fi p }
  let h₂ : B[X] := shiftEquiv g - g
  have hh₂_eq : h₂ =
      ∑ i ∈ Finset.range m, m.choose i • (Polynomial.C (g.coeff m) * Polynomial.X ^ i) := by
    dsimp only [h₂, shiftEquiv]; change shiftFwd g - g = _
    conv_lhs => rw [hg_mon]
    rw [map_mul, map_pow, show shiftFwd (Polynomial.C (g.coeff m)) = Polynomial.C (g.coeff m)
        from Polynomial.eval₂_C _ _,
      show shiftFwd Polynomial.X = Polynomial.X + 1 from Polynomial.eval₂_X _ _, ← mul_sub,
      (Commute.one_right (Polynomial.X : B[X])).add_pow, Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (Nat.cast_commute (m.choose i) _).eq, ← mul_assoc,
      ← (Nat.cast_commute (m.choose i) _).eq, ← nsmul_eq_mul, smul_mul_assoc]
  have hh₂_zero : h₂ = 0 := hmin h₂
    (sub_mem (map_mem_jacobson_ringEquiv shiftEquiv hgJ) hgJ) fun j hj ↦ by
      rw [hh₂_eq, ← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      rw [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega), smul_zero]
  have hc0 := congrArg (fun p : B[X] ↦ p.coeff 0) hh₂_zero
  rw [Polynomial.coeff_zero, hh₂_eq, ← Polynomial.lcoeff_apply, map_sum,
    Finset.sum_eq_single 0] at hc0
  · simp only [Polynomial.lcoeff_apply, Nat.choose_zero_right, pow_zero, mul_one, one_smul,
      Polynomial.coeff_C_zero] at hc0
    exact hg_ne (Polynomial.leadingCoeff_eq_zero.mp (by rwa [Polynomial.leadingCoeff, hdeg_g]))
  · intro i _ hi0
    rw [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_C_mul_X_pow, ite_eq_right hi0.symm, smul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr hm_pos) h0

/-- **Amitsur's polynomial Jacobson vanishing theorem** for prime `PI`-algebras over a field `K`:
`Ring.jacobson (LaurentPolynomial A)[X] = ⊥`. -/
theorem jacobson_polynomial_laurent_eq_bot_of_isPI (K : Type*) {A : Type*} [Field K] [Ring A]
    [IsPrimeRing A] [Algebra K A] [Algebra.IsPI K A] :
    Ring.jacobson (LaurentPolynomial A)[X] = ⊥ := by
  obtain ⟨f₀, hf₀_ne, hsat₀⟩ :=
    (Algebra.isPI_iff_exists_ne_zero (K := K) (A := A)).mp inferInstance
  obtain ⟨⟨c, hc1, hsat_ml⟩, _, hnt_deg⟩ :=
    Algebra.exists_multilinear_satisfiesPoly_of_ne_zero hf₀_ne le_rfl hsat₀
  exact jacobson_polynomial_laurent_eq_bot (hnt_deg inferInstance).1 hc1 hsat_ml

end Ring
