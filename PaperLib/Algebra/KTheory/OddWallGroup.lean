module

public import PaperLib.Algebra.KTheory.RothenbergExactSequence

/-!
# Hyperbolic Unitary Formations, Odd Wall $L$-Groups, Field Vanishing, and $4$-Periodicity

Following C. T. C. Wall (*Surgery on Compact Manifolds*, Academic Press, 1970; 2nd ed., AMS, 1999,
Chapters 5–6) and A. A. Ranicki (*The algebraic theory of surgery. I. Foundations*, *Proc. London
Math. Soc. (3)* 40 (1980), no. 1, 87–192, §§5–6), this module constructs under standard Lean
axioms:

1. **Hyperbolic unitary groups, unitary formations, odd Wall $L$-groups $L_1^X$, and field
   vanishing**: `hyperbolicUnitarySubgroup`, `UnitaryFormation`, `IsElementaryHyperbolicGen`,
   `OddWallRel`, `oddWallLGroup`, `oddWallSEquivHInt`, and `oddWallLGroup_field_subsingleton`
   ($L_1^h(K, \sigma, \varepsilon) = 0$ for every field `K` of arbitrary characteristic).
2. **$4$-periodic Wall surgery obstruction groups $L_n^X(R, \sigma, \varepsilon)$**:
   `wallLGroup`, `wallLGroupPeriodicTwoEquiv`, `wallLGroupPeriodicFourEquiv`,
   `wallLGroup_periodic_four`, and `wallLGroupSEquivHInt`.

Projection API: `oddWallOf_def`, `wallLGroup_zero_eq`, `wallLGroup_two_eq`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace SurgeryLGroup

universe u

/-! ### 1. Hyperbolic Unitary Groups, Odd Wall $L$-Groups $L_1^X$, and Field Vanishing -/

/-- Subgroup $U_\varepsilon(m, R) \le \mathrm{GL}_{2m}(R)$ of invertible block matrices preserving
the standard split $\varepsilon$-quadratic form `fromBlocks 0 1 0 0` up to `S - epsDual I S`. -/
def hyperbolicUnitarySubgroup {R : Type u} [Ring R] (I : RingWithInvolution R) (m : ℕ) :
    Subgroup (GL (Fin m ⊕ Fin m) R) where
  carrier := {g | ∃ S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R,
    invConj I g.val * Matrix.fromBlocks 0 1 0 0 * g.val =
      Matrix.fromBlocks 0 1 0 0 + (S - epsDual I S)}
  one_mem' := ⟨0, by simp [Units.val_one, invConj_one, epsDual_zero]⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
    let J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := Matrix.fromBlocks 0 1 0 0
    refine ⟨invConj I g₂.val * S₁ * g₂.val + S₂, ?_⟩
    rw [Units.val_mul, invConj_mul]
    calc (invConj I g₂.val * invConj I g₁.val) * J * (g₁.val * g₂.val)
      _ = invConj I g₂.val * (invConj I g₁.val * J * g₁.val) * g₂.val := by
          simp only [Matrix.mul_assoc]
      _ = invConj I g₂.val * (J + (S₁ - epsDual I S₁)) * g₂.val := by rw [h₁]
      _ = J + ((invConj I g₂.val * S₁ * g₂.val + S₂) -
            epsDual I (invConj I g₂.val * S₁ * g₂.val + S₂)) := by
          rw [Matrix.mul_add, Matrix.add_mul, h₂, Matrix.mul_sub, Matrix.sub_mul,
            epsDual_add, epsDual_conj]; abel
  inv_mem' := by
    rintro g ⟨S, h⟩
    let J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := Matrix.fromBlocks 0 1 0 0
    let gi : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := g⁻¹.val
    refine ⟨-(invConj I gi * S * gi), ?_⟩
    have h1 := congrArg (fun M ↦ invConj I gi * M * gi) h
    have hL : invConj I gi * (invConj I g.val * J * g.val) * gi = J := by
      calc invConj I gi * (invConj I g.val * J * g.val) * gi
        _ = invConj I (g.val * gi) * J * (g.val * gi) := by
            rw [invConj_mul]; simp only [Matrix.mul_assoc]
        _ = J := by rw [Units.mul_inv, invConj_one, Matrix.one_mul, Matrix.mul_one]
    change invConj I gi * (invConj I g.val * J * g.val) * gi =
      invConj I gi * (J + (S - epsDual I S)) * gi at h1
    rw [hL, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      ← epsDual_conj I gi S] at h1
    rw [epsDual_neg]
    calc invConj I gi * J * gi
      _ = (invConj I gi * J * gi +
            (invConj I gi * S * gi - epsDual I (invConj I gi * S * gi))) +
            (-(invConj I gi * S * gi) - -epsDual I (invConj I gi * S * gi)) := by abel
      _ = J + (-(invConj I gi * S * gi) - -epsDual I (invConj I gi * S * gi)) := by
          rw [← h1]

@[simp] theorem mem_hyperbolicUnitarySubgroup_iff {R : Type u} [Ring R] (I : RingWithInvolution R)
    {m : ℕ} {g : GL (Fin m ⊕ Fin m) R} :
    g ∈ hyperbolicUnitarySubgroup I m ↔
      ∃ S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R,
        invConj I g.val * Matrix.fromBlocks 0 1 0 0 * g.val =
          Matrix.fromBlocks 0 1 0 0 + (S - epsDual I S) :=
  Iff.rfl

/-- Upper hyperbolic transvection `fromBlocks 1 (T* - σ(ε) T) 0 1 ∈ U_ε(m, R)`. -/
def upperHyperbolicTransvection {R : Type u} [Ring R] (I : RingWithInvolution R) {m : ℕ}
    (T : Matrix (Fin m) (Fin m) R) : hyperbolicUnitarySubgroup I m :=
  let B : Matrix (Fin m) (Fin m) R := invConj I T - I.sigma (I.eps : R) • T
  ⟨⟨Matrix.fromBlocks 1 B 0 1, Matrix.fromBlocks 1 (-B) 0 1,
    by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one],
    by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]⟩,
   ⟨Matrix.fromBlocks 0 0 0 T, by
      rw [invConj_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [invConj_one, invConj_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        add_zero, zero_add]
      have hB : invConj I B = T - epsDual I T := by
        ext i j
        simp only [B, invConj_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          I.sigma_sub, I.sigma_mul, I.sigma_sigma, epsDual_apply]
        rw [I.eps_central]
      rw [hB]
      ext (i | i) (j | j) <;> simp [epsDual_apply]⟩⟩

/-- Lower hyperbolic transvection `fromBlocks 1 0 (T - epsDual I T) 1 ∈ U_ε(m, R)`. -/
def lowerHyperbolicTransvection {R : Type u} [Ring R] (I : RingWithInvolution R) {m : ℕ}
    (T : Matrix (Fin m) (Fin m) R) : hyperbolicUnitarySubgroup I m :=
  let C : Matrix (Fin m) (Fin m) R := T - epsDual I T
  ⟨⟨Matrix.fromBlocks 1 0 C 1, Matrix.fromBlocks 1 0 (-C) 1,
    by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one],
    by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]⟩,
   ⟨Matrix.fromBlocks T 0 0 0, by
      rw [invConj_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [invConj_one, invConj_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
        Matrix.mul_one, add_zero, zero_add]
      ext (i | i) (j | j) <;> simp [C, epsDual_apply]⟩⟩

private theorem single_idem_props {R : Type u} [Ring R] (I : RingWithInvolution R) {m : ℕ}
    (i : Fin m) :
    let E : Matrix (Fin m) (Fin m) R := Matrix.single i i 1
    E * E = E ∧ invConj I E = E ∧ (1 - E) * E = 0 ∧ E * (1 - E) = 0 ∧
      (1 - E) * (1 - E) + E = 1 := by
  intro E
  have hEE : E * E = E := by simp [E]
  have hinvE : invConj I E = E := by
    ext a b; simp only [E, invConj_apply, Matrix.single]
    by_cases h : i = b ∧ i = a
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬(i = a ∧ i = b) := fun ⟨ha, hb⟩ ↦ h ⟨hb, ha⟩
      simp [h, h']
  have h1E : (1 - E) * E = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hEE, sub_self]
  have hE1 : E * (1 - E) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hEE, sub_self]
  exact ⟨hEE, hinvE, h1E, hE1, by rw [Matrix.sub_mul, Matrix.one_mul, hE1, sub_zero,
    sub_add_cancel]⟩

/-- Elementary hyperbolic coordinate flip $\sigma_i \in U_\varepsilon(m, R)$ exchanging the $i$-th
standard basis vector with its dual basis vector. -/
def hyperbolicCoordFlip {R : Type u} [Ring R] (I : RingWithInvolution R) {m : ℕ} (i : Fin m) :
    hyperbolicUnitarySubgroup I m :=
  let E : Matrix (Fin m) (Fin m) R := Matrix.single i i 1
  ⟨⟨Matrix.fromBlocks (1 - E) E ((I.eps : R) • E) (1 - E),
    Matrix.fromBlocks (1 - E) (I.sigma (I.eps : R) • E) E (1 - E),
    by obtain ⟨hEE, _, h1E, hE1, h11_s⟩ := single_idem_props I i
       have h11 : (1 - E) * (1 - E) + E * E = 1 := by rw [hEE, h11_s]
       rw [Matrix.fromBlocks_multiply]
       have h12 : (1 - E) * (I.sigma (I.eps : R) • E) + E * (1 - E) = 0 := by
         rw [mul_central_smul I.sigma_eps_central, h1E, smul_zero, hE1, add_zero]
       have h21 : ((I.eps : R) • E) * (1 - E) + (1 - E) * E = 0 := by
         rw [Matrix.smul_mul, hE1, smul_zero, h1E, add_zero]
       have h22 : ((I.eps : R) • E) * (I.sigma (I.eps : R) • E) + (1 - E) * (1 - E) = 1 := by
         rw [Matrix.smul_mul, mul_central_smul I.sigma_eps_central, hEE, smul_smul,
           I.eps_mul_sigma_eps, one_smul, add_comm, h11_s]
       rw [h11, h12, h21, h22, Matrix.fromBlocks_one],
    by obtain ⟨hEE, _, h1E, hE1, h11_s⟩ := single_idem_props I i
       have h11 : (1 - E) * (1 - E) + E * E = 1 := by rw [hEE, h11_s]
       rw [Matrix.fromBlocks_multiply]
       have h11' : (1 - E) * (1 - E) + (I.sigma (I.eps : R) • E) * ((I.eps : R) • E) = 1 := by
         rw [Matrix.smul_mul, mul_eps_smul, hEE, smul_smul, I.sigma_eps_mul_eps, one_smul, h11_s]
       have h12 : (1 - E) * E + (I.sigma (I.eps : R) • E) * (1 - E) = 0 := by
         rw [h1E, Matrix.smul_mul, hE1, smul_zero, add_zero]
       have h21 : E * (1 - E) + (1 - E) * ((I.eps : R) • E) = 0 := by
         rw [hE1, mul_eps_smul, h1E, smul_zero, add_zero]
       have h22 : E * E + (1 - E) * (1 - E) = 1 := by rw [add_comm, h11]
       rw [h11', h12, h21, h22, Matrix.fromBlocks_one]⟩,
   ⟨Matrix.fromBlocks 0 (-E) 0 0, by
      obtain ⟨hEE, hinvE, h1E, hE1, _⟩ := single_idem_props I i
      have hinvM : invConj I (Matrix.fromBlocks (1 - E) E ((I.eps : R) • E) (1 - E)) =
          Matrix.fromBlocks (1 - E) (I.sigma (I.eps : R) • E) E (1 - E) := by
        rw [invConj_fromBlocks, invConj_sub, invConj_one, hinvE]
        congr 1; ext a b
        simp only [invConj_apply, Matrix.smul_apply, smul_eq_mul, I.sigma_mul]
        have h2 : I.sigma (E b a) = E a b := by
          have := congrArg (fun X ↦ X a b) hinvE; simpa [invConj_apply] using this
        rw [h2, I.sigma_eps_central]
      rw [hinvM, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
      have hp11 : (1 - E) * ((I.eps : R) • E) = 0 := by rw [mul_eps_smul, h1E, smul_zero]
      have hp12 : (1 - E) * (1 - E) = 1 - E := by rw [Matrix.sub_mul, Matrix.one_mul, hE1, sub_zero]
      have hp21 : E * ((I.eps : R) • E) = (I.eps : R) • E := by rw [mul_eps_smul, hEE]
      rw [hp11, hp12, hp21, hE1, epsDual_def, invConj_fromBlocks, invConj_zero, invConj_neg, hinvE]
      ext (a | a) (b | b) <;> simp [E, Matrix.single, sub_eq_add_neg]⟩⟩

/-- Hyperbolic block embedding `A ↦ fromBlocks A 0 0 ((A⁻¹)*) ∈ U_ε(m, R)` for `A ∈ GL_m(R)`. -/
def hyperbolicDiagGL {R : Type u} [Ring R] (I : RingWithInvolution R) {m : ℕ}
    (A : GL (Fin m) R) : hyperbolicUnitarySubgroup I m :=
  ⟨⟨Matrix.fromBlocks A.val 0 0 (invConj I A⁻¹.val),
    Matrix.fromBlocks A⁻¹.val 0 0 (invConj I A.val),
    by have h2 : invConj I A⁻¹.val * invConj I A.val = 1 := by
         rw [← invConj_mul, Units.mul_inv, invConj_one]
       rw [Matrix.fromBlocks_multiply]; simp [Units.mul_inv, h2, Matrix.fromBlocks_one],
    by have h1 : invConj I A.val * invConj I A⁻¹.val = 1 := by
         rw [← invConj_mul, Units.inv_mul, invConj_one]
       rw [Matrix.fromBlocks_multiply]; simp [Units.inv_mul, h1, Matrix.fromBlocks_one]⟩,
   ⟨0, by
      have h1 : invConj I A.val * invConj I A⁻¹.val = 1 := by
        rw [← invConj_mul, Units.inv_mul, invConj_one]
      rw [invConj_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [invConj_zero, h1, epsDual_zero]⟩⟩

/-- Nonsingular split $\varepsilon$-quadratic unitary formation $(H_\varepsilon(R^m); \alpha)$
represented by its hyperbolic automorphism $\alpha \in U_\varepsilon(m, R)$ (Wall, *Surgery on
Compact Manifolds*, Chapter 6; Ranicki, *Proc. LMS* 40 (1980), §5). -/
structure UnitaryFormation {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u where
  /-- Half-rank `m` of $H_\varepsilon(R^m) = R^m \oplus (R^m)^*$. -/
  m : ℕ
  /-- Hyperbolic unitary automorphism $\alpha \in U_\varepsilon(m, R)$. -/
  aut : hyperbolicUnitarySubgroup I m

namespace UnitaryFormation

/-- Stabilization `U_ε(m, R) → U_ε(m + 1,
  R)` extending `α` by the identity on a hyperbolic plane. -/
def stabilize {R : Type u} [Ring R] {I : RingWithInvolution R}
    (F : UnitaryFormation I) : UnitaryFormation I := by
  let e : (Fin F.m ⊕ Fin 1) ⊕ (Fin F.m ⊕ Fin 1) ≃ Fin (F.m + 1) ⊕ Fin (F.m + 1) :=
    Equiv.sumCongr finSumFinEquiv finSumFinEquiv
  let eSwap : (Fin F.m ⊕ Fin F.m) ⊕ (Fin 1 ⊕ Fin 1) ≃ (Fin F.m ⊕ Fin 1) ⊕ (Fin F.m ⊕ Fin 1) :=
    Equiv.sumSumSumComm (Fin F.m) (Fin F.m) (Fin 1) (Fin 1)
  let eTot : (Fin F.m ⊕ Fin F.m) ⊕ (Fin 1 ⊕ Fin 1) ≃ Fin (F.m + 1) ⊕ Fin (F.m + 1) :=
    eSwap.trans e
  let gBlk : GL ((Fin F.m ⊕ Fin F.m) ⊕ (Fin 1 ⊕ Fin 1)) R :=
    ⟨Matrix.fromBlocks F.aut.1.val 0 0 1,
     Matrix.fromBlocks F.aut.1⁻¹.val 0 0 1,
     by rw [Matrix.fromBlocks_multiply]; simp [Units.mul_inv, Matrix.fromBlocks_one],
     by rw [Matrix.fromBlocks_multiply]; simp [Units.inv_mul, Matrix.fromBlocks_one]⟩
  let gStab : GL (Fin (F.m + 1) ⊕ Fin (F.m + 1)) R :=
    ⟨Matrix.reindex eTot eTot gBlk.val, Matrix.reindex eTot eTot gBlk⁻¹.val,
     by dsimp [Matrix.reindex]; rw [Matrix.submatrix_mul_equiv, Units.mul_inv]; simp,
     by dsimp [Matrix.reindex]; rw [Matrix.submatrix_mul_equiv, Units.inv_mul]; simp⟩
  refine ⟨F.m + 1, ⟨gStab, ?_⟩⟩
  obtain ⟨S, hS⟩ := F.aut.2
  let Jm : Matrix (Fin F.m ⊕ Fin F.m) (Fin F.m ⊕ Fin F.m) R := Matrix.fromBlocks 0 1 0 0
  let J1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R := Matrix.fromBlocks 0 1 0 0
  let Jm1 : Matrix (Fin (F.m + 1) ⊕ Fin (F.m + 1)) (Fin (F.m + 1) ⊕ Fin (F.m + 1)) R :=
    Matrix.fromBlocks 0 1 0 0
  refine ⟨Matrix.reindex eTot eTot (Matrix.fromBlocks S 0 0 0), ?_⟩
  have hJ : Jm1 = Matrix.reindex eTot eTot (Matrix.fromBlocks Jm 0 0 J1) := by
    ext i j
    obtain ⟨a, rfl⟩ := eTot.surjective i
    obtain ⟨b, rfl⟩ := eTot.surjective j
    simp only [eTot, e, eSwap, Equiv.trans_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
        Jm, J1, Jm1, Equiv.sumSumSumComm, Matrix.one_apply, finSumFinEquiv.injective.eq_iff]
  change invConj I (Matrix.reindex eTot eTot gBlk.val) * Jm1 *
    Matrix.reindex eTot eTot gBlk.val = Jm1 + _
  rw [hJ, invConj_reindex, epsDual_reindex]
  simp only [Matrix.reindex_apply, gBlk]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, invConj_fromBlocks,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [invConj_zero, invConj_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
    Matrix.mul_one, add_zero, zero_add]
  change Matrix.submatrix (Matrix.fromBlocks (invConj I F.aut.1.val * Jm * F.aut.1.val) 0 0 J1)
    ⇑eTot.symm ⇑eTot.symm = _
  rw [hS, epsDual_def, epsDual_def, invConj_fromBlocks, invConj_zero]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.submatrix_apply]
  rcases eTot.symm i with a | a <;> rcases eTot.symm j with b | b <;> simp [Jm]

end UnitaryFormation

/-- Elementary generators of $E U_\varepsilon(m, R)$ and $\Sigma_\varepsilon(m, R)$ for decoration
`d` (with Whitehead torsion trivial in `WallWhiteheadGroup I` when `d = .s`). -/
inductive IsElementaryHyperbolicGen (d : Decoration) {R : Type u} [Ring R]
    (I : RingWithInvolution R) (m : ℕ) : hyperbolicUnitarySubgroup I m → Prop
  /-- Upper hyperbolic transvection. -/
  | upper (T : Matrix (Fin m) (Fin m) R) :
      IsElementaryHyperbolicGen d I m (upperHyperbolicTransvection I T)
  /-- Lower hyperbolic transvection. -/
  | lower (T : Matrix (Fin m) (Fin m) R) :
      IsElementaryHyperbolicGen d I m (lowerHyperbolicTransvection I T)
  /-- Elementary coordinate flip $\sigma_i$. -/
  | flip (i : Fin m) :
      IsElementaryHyperbolicGen d I m (hyperbolicCoordFlip I i)
  /-- Block-diagonal $\mathrm{GL}_m(R)$ embedding (simple when `d = .s`). -/
  | diag (A : GL (Fin m) R)
      (hA : d = .s →
        QuotientGroup.mk' (wallTrivialTorsion I) (TauCeti.AlgebraicK1.mk R m A) = 1) :
      IsElementaryHyperbolicGen d I m (hyperbolicDiagGL I A)

/-- Defining relations for the odd Wall surgery obstruction group $L_1^X(R, \sigma,
  \varepsilon)$. -/
inductive OddWallRel (d : Decoration) {R : Type u} [Ring R] (I : RingWithInvolution R) :
    FreeAbelianGroup (UnitaryFormation I) → Prop
  /-- Group multiplication in $U_\varepsilon(m, R)$ becomes addition in $L_1^X$. -/
  | mul (m : ℕ) (g₁ g₂ : hyperbolicUnitarySubgroup I m) :
      OddWallRel d I (FreeAbelianGroup.of ⟨m, g₁ * g₂⟩ -
        FreeAbelianGroup.of ⟨m, g₁⟩ - FreeAbelianGroup.of ⟨m, g₂⟩)
  /-- Stabilization invariance $U_\varepsilon(m, R) \to U_\varepsilon(m + 1, R)$. -/
  | stabilize (F : UnitaryFormation I) :
      OddWallRel d I (FreeAbelianGroup.of F.stabilize - FreeAbelianGroup.of F)
  /-- Triviality of elementary transvections, coordinate flips, and (decorated) $\mathrm{GL}_m$. -/
  | elementary (m : ℕ) (g : hyperbolicUnitarySubgroup I m)
      (hg : IsElementaryHyperbolicGen d I m g) :
      OddWallRel d I (FreeAbelianGroup.of ⟨m, g⟩)

/-- **Odd Wall Surgery Obstruction Group** $L_1^X(R, \sigma, \varepsilon)$ for $X \in \{s, h, p\}$
(Wall, *Surgery on Compact Manifolds*, Chapter 6; Ranicki, *Proc. LMS* 40 (1980), §5). -/
abbrev oddWallLGroup (d : Decoration) {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u :=
  FreeAbelianGroup (UnitaryFormation I) ⧸ AddSubgroup.closure {x | OddWallRel d I x}

instance instAddCommGroupOddWallLGroup (d : Decoration) {R : Type u} [Ring R]
    (I : RingWithInvolution R) : AddCommGroup (oddWallLGroup d I) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- Class of a unitary formation in `oddWallLGroup d I`. -/
def oddWallOf (d : Decoration) {R : Type u} [Ring R] {I : RingWithInvolution R}
    (F : UnitaryFormation I) : oddWallLGroup d I :=
  QuotientAddGroup.mk' (AddSubgroup.closure {x | OddWallRel d I x}) (FreeAbelianGroup.of F)

theorem oddWallOf_def (d : Decoration) {R : Type u} [Ring R] {I : RingWithInvolution R}
    (F : UnitaryFormation I) :
    oddWallOf d F =
      QuotientAddGroup.mk' (AddSubgroup.closure {x | OddWallRel d I x}) (FreeAbelianGroup.of F) :=
  rfl

theorem oddWallOf_mul (d : Decoration) {R : Type u} [Ring R] {I : RingWithInvolution R}
    (m : ℕ) (g₁ g₂ : hyperbolicUnitarySubgroup I m) :
    oddWallOf d ⟨m, g₁ * g₂⟩ = oddWallOf d ⟨m, g₁⟩ + oddWallOf d ⟨m, g₂⟩ := by
  rw [oddWallOf_def, oddWallOf_def, oddWallOf_def, ← map_add, ← sub_eq_zero, ← map_sub,
    sub_add_eq_sub_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (OddWallRel.mul m g₁ g₂))

@[simp] theorem oddWallOf_one (d : Decoration) {R : Type u} [Ring R] (I : RingWithInvolution R)
    (m : ℕ) : oddWallOf d (⟨m, 1⟩ : UnitaryFormation I) = 0 := by
  have h := oddWallOf_mul d (I := I) m 1 1
  rw [mul_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem oddWallOf_elementary (d : Decoration) {R : Type u} [Ring R] {I : RingWithInvolution R}
    {m : ℕ} {g : hyperbolicUnitarySubgroup I m} (hg : IsElementaryHyperbolicGen d I m g) :
    oddWallOf d ⟨m, g⟩ = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (OddWallRel.elementary m g hg))

/-- Over $\mathbb{Z}$, $\mathrm{Wh}(\{1\}) = 0$ identifies $L_1^s(\mathbb{Z}, \sigma, \varepsilon)
\xrightarrow{\sim} L_1^h(\mathbb{Z}, \sigma, \varepsilon)$. -/
def oddWallSEquivHInt (I : RingWithInvolution ℤ) :
    oddWallLGroup .s I ≃+ oddWallLGroup .h I := by
  have hgen (m : ℕ) (g : hyperbolicUnitarySubgroup I m) :
      IsElementaryHyperbolicGen .s I m g ↔ IsElementaryHyperbolicGen .h I m g :=
    ⟨fun h ↦ by
      rcases h with ⟨T⟩ | ⟨T⟩ | ⟨i⟩ | ⟨A, _⟩
      · exact .upper T
      · exact .lower T
      · exact .flip i
      · exact .diag A fun hd ↦ (nomatch hd),
     fun h ↦ by
      rcases h with ⟨T⟩ | ⟨T⟩ | ⟨i⟩ | ⟨A, _⟩
      · exact .upper T
      · exact .lower T
      · exact .flip i
      · exact .diag A fun _ ↦ (subsingleton_wallWhiteheadGroup_int I).elim _ _⟩
  have hrel (x : FreeAbelianGroup (UnitaryFormation I)) :
      OddWallRel .s I x ↔ OddWallRel .h I x :=
    ⟨fun h ↦ by
      rcases h with ⟨m, g₁, g₂⟩ | ⟨F⟩ | ⟨m, g, hg⟩
      · exact .mul m g₁ g₂
      · exact .stabilize F
      · exact .elementary m g ((hgen m g).mp hg),
     fun h ↦ by
      rcases h with ⟨m, g₁, g₂⟩ | ⟨F⟩ | ⟨m, g, hg⟩
      · exact .mul m g₁ g₂
      · exact .stabilize F
      · exact .elementary m g ((hgen m g).mpr hg)⟩
  have hsub : AddSubgroup.closure {x | OddWallRel .s I x} =
      AddSubgroup.closure {x | OddWallRel .h I x} := by
    congr 1; ext x; exact hrel x
  exact QuotientAddGroup.quotientAddEquivOfEq hsub

section FieldOddVanishing

private def elemSubgroup {K : Type u} [Field K] (I : RingWithInvolution K) (m : ℕ) :
    Subgroup (hyperbolicUnitarySubgroup I m) :=
  Subgroup.closure {g | IsElementaryHyperbolicGen .h I m g}

private theorem diag_mem_elemSubgroup {K : Type u} [Field K] (I : RingWithInvolution K) {m : ℕ}
    (A : GL (Fin m) K) : hyperbolicDiagGL I A ∈ elemSubgroup I m :=
  Subgroup.subset_closure (IsElementaryHyperbolicGen.diag A fun h ↦ nomatch h)

private theorem upper_mem_elemSubgroup {K : Type u} [Field K] (I : RingWithInvolution K) {m : ℕ}
    (T : Matrix (Fin m) (Fin m) K) : upperHyperbolicTransvection I T ∈ elemSubgroup I m :=
  Subgroup.subset_closure (IsElementaryHyperbolicGen.upper T)

private theorem lower_mem_elemSubgroup {K : Type u} [Field K] (I : RingWithInvolution K) {m : ℕ}
    (T : Matrix (Fin m) (Fin m) K) : lowerHyperbolicTransvection I T ∈ elemSubgroup I m :=
  Subgroup.subset_closure (IsElementaryHyperbolicGen.lower T)

private theorem flip_mem_elemSubgroup {K : Type u} [Field K] (I : RingWithInvolution K) {m : ℕ}
    (i : Fin m) : hyperbolicCoordFlip I i ∈ elemSubgroup I m :=
  Subgroup.subset_closure (IsElementaryHyperbolicGen.flip i)

private theorem ite_true {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

private theorem ite_false {α : Type*} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by simp [h]

private abbrev ulBlock {R : Type u} {m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ M (Sum.inl i) (Sum.inl j)

private abbrev urBlock {R : Type u} {m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ M (Sum.inl i) (Sum.inr j)

private abbrev llBlock {R : Type u} {m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ M (Sum.inr i) (Sum.inl j)

private abbrev lrBlock {R : Type u} {m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ M (Sum.inr i) (Sum.inr j)

private theorem eq_fromBlocks_blocks {R : Type u} {m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    M = Matrix.fromBlocks (ulBlock M) (urBlock M) (llBlock M) (lrBlock M) := by
  ext (i | i) (j | j) <;> rfl

private theorem unitary_block_relations {R : Type u} [Ring R] (I : RingWithInvolution R) {m : ℕ}
    (g : hyperbolicUnitarySubgroup I m) :
    ∃ (S₁₁ S₂₂ : Matrix (Fin m) (Fin m) R),
      invConj I (ulBlock g.1.val) * llBlock g.1.val = S₁₁ - epsDual I S₁₁ ∧
      invConj I (urBlock g.1.val) * lrBlock g.1.val = S₂₂ - epsDual I S₂₂ ∧
      invConj I (ulBlock g.1.val) * lrBlock g.1.val +
        (I.eps : R) • (invConj I (llBlock g.1.val) * urBlock g.1.val) = 1 := by
  obtain ⟨S, hS⟩ := g.2
  let gM : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := g.1.val
  let A := ulBlock gM; let B := urBlock gM; let C := llBlock gM; let D := lrBlock gM
  have hgM : gM = Matrix.fromBlocks A B C D := eq_fromBlocks_blocks gM
  have hS_blk : S = Matrix.fromBlocks (ulBlock S) (urBlock S) (llBlock S) (lrBlock S) :=
    eq_fromBlocks_blocks S
  change invConj I gM * Matrix.fromBlocks 0 1 0 0 * gM =
    Matrix.fromBlocks 0 1 0 0 + (S - epsDual I S) at hS
  rw [hgM, hS_blk, invConj_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    epsDual_def, invConj_fromBlocks] at hS
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add] at hS
  refine ⟨ulBlock S, lrBlock S, ?_, ?_, ?_⟩
  · ext i j
    have h11 := congrArg (fun X ↦ X (Sum.inl i) (Sum.inl j)) hS
    simpa [epsDual_def] using h11
  · ext i j
    have h22 := congrArg (fun X ↦ X (Sum.inr i) (Sum.inr j)) hS
    simpa [epsDual_def] using h22
  · ext i j
    have h12 := congrArg (fun X ↦ X (Sum.inl i) (Sum.inr j)) hS
    have h21 := congrArg (fun X ↦ X (Sum.inr j) (Sum.inl i)) hS
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, zero_add, smul_eq_mul] at h12 h21
    have hBC : ((I.eps : R) • (invConj I C * B)) i j =
        (I.eps : R) * I.sigma ((invConj I B * C) j i) := by
      have hconj : invConj I (invConj I B * C) = invConj I C * B := by
        rw [invConj_mul, invConj_invConj]
      rw [← hconj]; rfl
    rw [Matrix.add_apply, hBC, h12, h21, I.sigma_sub, I.sigma_mul, invConj_apply, invConj_apply,
      I.sigma_sigma]
    have hc : (I.eps : R) * (urBlock S i j * I.sigma (I.eps : R)) = urBlock S i j := by
      rw [← mul_assoc, I.eps_central, mul_assoc, I.eps_mul_sigma_eps, mul_one]
    rw [mul_sub, hc]; abel

private theorem mem_elemSubgroup_of_ulBlock_eq_one {K : Type u} [Field K]
    (I : RingWithInvolution K) {m : ℕ} (g : hyperbolicUnitarySubgroup I m)
    (hA : ulBlock g.1.val = 1) : g ∈ elemSubgroup I m := by
  obtain ⟨S₁₁, _, hAC, _, _⟩ := unitary_block_relations I g
  rw [hA, invConj_one, Matrix.one_mul] at hAC
  let u := lowerHyperbolicTransvection I (-S₁₁)
  let g₁ := u * g
  have hg₁_blocks : ulBlock g₁.1.val = 1 ∧ llBlock g₁.1.val = 0 := by
    have hgM := eq_fromBlocks_blocks g.1.val
    have hmul : g₁.1.val =
        Matrix.fromBlocks 1 0 ((-S₁₁) - epsDual I (-S₁₁)) 1 *
          Matrix.fromBlocks 1 (urBlock g.1.val) (llBlock g.1.val) (lrBlock g.1.val) := by
      change u.1.val * g.1.val = _
      rw [hgM, hA]; rfl
    rw [Matrix.fromBlocks_multiply] at hmul
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, add_zero] at hmul
    have hC0 : ((-S₁₁ - epsDual I (-S₁₁)) + llBlock g.1.val) = 0 := by
      rw [hAC, epsDual_neg]; abel
    rw [hC0] at hmul
    exact ⟨by ext i j; exact congrArg (fun X ↦ X (Sum.inl i) (Sum.inl j)) hmul,
           by ext i j; exact congrArg (fun X ↦ X (Sum.inr i) (Sum.inl j)) hmul⟩
  obtain ⟨_, S₂₂, _, hBD₁, hAD₁⟩ := unitary_block_relations I g₁
  rw [hg₁_blocks.1, hg₁_blocks.2, invConj_one, invConj_zero, Matrix.one_mul, Matrix.zero_mul,
    smul_zero, add_zero] at hAD₁
  rw [hAD₁, Matrix.mul_one] at hBD₁
  have hB₁ : urBlock g₁.1.val = invConj I S₂₂ - I.sigma (I.eps : K) • S₂₂ := by
    have h := congrArg (invConj I) hBD₁
    rw [invConj_invConj, invConj_sub] at h
    rw [h]; congr 1; ext i j
    simp only [invConj_apply, epsDual_apply, Matrix.smul_apply, smul_eq_mul, I.sigma_mul,
      I.sigma_sigma]
    exact (I.sigma_eps_central (S₂₂ i j)).symm
  have hg₁_eq : g₁ = upperHyperbolicTransvection I S₂₂ := by
    apply Subtype.ext; apply Units.ext
    rw [eq_fromBlocks_blocks g₁.1.val, hg₁_blocks.1, hg₁_blocks.2, hAD₁, hB₁]; rfl
  have hg₁_mem : g₁ ∈ elemSubgroup I m := by rw [hg₁_eq]; exact upper_mem_elemSubgroup I S₂₂
  have hu_mem : u ∈ elemSubgroup I m := lower_mem_elemSubgroup I (-S₁₁)
  have heq : g = u⁻¹ * g₁ := by simp [g₁]
  rw [heq]; exact (elemSubgroup I m).mul_mem ((elemSubgroup I m).inv_mem hu_mem) hg₁_mem

private def swapGL {K : Type u} [Field K] {m : ℕ} (a b : Fin m) : GL (Fin m) K :=
  ⟨(1 : Matrix (Fin m) (Fin m) K).submatrix (Equiv.swap a b) (Equiv.refl _),
   (1 : Matrix (Fin m) (Fin m) K).submatrix (Equiv.refl _) (Equiv.swap a b),
   by rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]
      ext i j; simp [Matrix.one_apply, (Equiv.swap a b).injective.eq_iff],
   by rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]; rfl⟩

private theorem swapGL_mul_apply {K : Type u} [Field K] {m : ℕ} (a b : Fin m)
    (X : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    ((swapGL (K := K) a b).val * X) i j = X (Equiv.swap a b i) j := by
  simp [swapGL, Matrix.mul_apply, Matrix.one_apply]

private theorem mul_swapGL_apply {K : Type u} [Field K] {m : ℕ} (a b : Fin m)
    (X : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (X * (swapGL (K := K) a b).val) i j = X i (Equiv.swap a b j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap a b j)]
  · simp [swapGL, Matrix.one_apply]
  · intro l _ hl
    have hne : Equiv.swap a b l ≠ j := fun h0 ↦ hl (by rw [← h0, Equiv.swap_apply_self])
    simp [swapGL, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem invConj_swapGL {K : Type u} [Field K] (I : RingWithInvolution K) {m : ℕ}
    (a b : Fin m) :
    invConj I (swapGL (K := K) a b)⁻¹.val = (swapGL (K := K) a b).val := by
  ext i j
  change I.sigma (if j = Equiv.swap a b i then (1 : K) else 0) =
    if Equiv.swap a b i = j then 1 else 0
  by_cases h : Equiv.swap a b i = j
  · subst h; simp
  · have h' : j ≠ Equiv.swap a b i := Ne.symm h
    simp [h, h']

private def rowShearGL {K : Type u} [Field K] {m : ℕ} (k₀ : Fin m) (w : Fin m → K)
    (hw : w k₀ = 0) : GL (Fin m) K :=
  let N : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ if i = k₀ then w j else 0
  have hNN : N * N = 0 := by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    dsimp only [N, Matrix.of_apply]
    by_cases hl : l = k₀
    · subst hl; simp [hw]
    · simp [hl]
  ⟨1 + N, 1 - N,
   by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hNN, sub_zero,
        sub_add_cancel],
   by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hNN, add_zero,
        add_sub_cancel_right]⟩

private theorem rowShearGL_val {K : Type u} [Field K] {m : ℕ} (k₀ : Fin m) (w : Fin m → K)
    (hw : w k₀ = 0) :
    (rowShearGL k₀ w hw).val = 1 + Matrix.of fun i j ↦ if i = k₀ then w j else 0 := rfl

private def colShearGL {K : Type u} [Field K] {m : ℕ} (k₀ : Fin m) (u : Fin m → K)
    (hu : u k₀ = 0) : GL (Fin m) K :=
  let N : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ if j = k₀ then u i else 0
  have hNN : N * N = 0 := by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    dsimp only [N, Matrix.of_apply]
    by_cases hl : l = k₀
    · subst hl; simp [hu]
    · simp [hl]
  ⟨1 + N, 1 - N,
   by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hNN, sub_zero,
        sub_add_cancel],
   by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hNN, add_zero,
        add_sub_cancel_right]⟩

private theorem colShearGL_val {K : Type u} [Field K] {m : ℕ} (k₀ : Fin m) (u : Fin m → K)
    (hu : u k₀ = 0) :
    (colShearGL k₀ u hu).val = 1 + Matrix.of fun i j ↦ if j = k₀ then u i else 0 := rfl

private def diagScaleGL {K : Type u} [Field K] {m : ℕ} (k₀ : Fin m) (c : Kˣ) : GL (Fin m) K :=
  ⟨Matrix.diagonal fun i ↦ if i = k₀ then (c : K) else 1,
   Matrix.diagonal fun i ↦ if i = k₀ then (↑c⁻¹ : K) else 1,
   by rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases hi : i = j
      · subst hi; by_cases hk : i = k₀ <;> simp [hk]
      · simp [Matrix.diagonal_apply_ne _ hi, Matrix.one_apply_ne hi],
   by rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases hi : i = j
      · subst hi; by_cases hk : i = k₀ <;> simp [hk]
      · simp [Matrix.diagonal_apply_ne _ hi, Matrix.one_apply_ne hi]⟩

private def HasIdPrefix {K : Type u} [Field K] {m : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ i j : Fin m, (i.val < k ∨ j.val < k) → A i j = if i = j then 1 else 0

private theorem ulBlock_diagGL_mul {K : Type u} [Field K] (I : RingWithInvolution K) {m : ℕ}
    (P : GL (Fin m) K) (g : hyperbolicUnitarySubgroup I m) :
    ulBlock (hyperbolicDiagGL I P * g).1.val = P.val * ulBlock g.1.val := by
  ext i j
  have hg := eq_fromBlocks_blocks g.1.val
  change (Matrix.fromBlocks P.val 0 0 (invConj I P⁻¹.val) * g.1.val) (Sum.inl i) (Sum.inl j) = _
  rw [hg, Matrix.fromBlocks_multiply]; simp [ulBlock]

private theorem llBlock_diagGL_mul {K : Type u} [Field K] (I : RingWithInvolution K) {m : ℕ}
    (P : GL (Fin m) K) (g : hyperbolicUnitarySubgroup I m) :
    llBlock (hyperbolicDiagGL I P * g).1.val = invConj I P⁻¹.val * llBlock g.1.val := by
  ext i j
  have hg := eq_fromBlocks_blocks g.1.val
  change (Matrix.fromBlocks P.val 0 0 (invConj I P⁻¹.val) * g.1.val) (Sum.inr i) (Sum.inl j) = _
  rw [hg, Matrix.fromBlocks_multiply]; simp [llBlock]

private theorem ulBlock_mul_diagGL {K : Type u} [Field K] (I : RingWithInvolution K) {m : ℕ}
    (g : hyperbolicUnitarySubgroup I m) (Q : GL (Fin m) K) :
    ulBlock (g * hyperbolicDiagGL I Q).1.val = ulBlock g.1.val * Q.val := by
  ext i j
  have hg := eq_fromBlocks_blocks g.1.val
  change (g.1.val * Matrix.fromBlocks Q.val 0 0 (invConj I Q⁻¹.val)) (Sum.inl i) (Sum.inl j) = _
  rw [hg, Matrix.fromBlocks_multiply]; simp [ulBlock]

private theorem ulBlock_flip_mul {K : Type u} [Field K] (I : RingWithInvolution K) {m : ℕ}
    (k₀ : Fin m) (g : hyperbolicUnitarySubgroup I m) (i j : Fin m) :
    ulBlock (hyperbolicCoordFlip I k₀ * g).1.val i j =
      if i = k₀ then llBlock g.1.val k₀ j else ulBlock g.1.val i j := by
  let E : Matrix (Fin m) (Fin m) K := Matrix.single k₀ k₀ 1
  have hg := eq_fromBlocks_blocks g.1.val
  change (Matrix.fromBlocks (1 - E) E ((I.eps : K) • E) (1 - E) * g.1.val)
    (Sum.inl i) (Sum.inl j) = _
  rw [hg, Matrix.fromBlocks_multiply]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.sub_mul, Matrix.one_mul]
  have hEA (X : Matrix (Fin m) (Fin m) K) :
      (E * X) i j = if i = k₀ then X k₀ j else 0 := by
    simp only [E, Matrix.mul_apply, Matrix.single]
    rcases eq_or_ne i k₀ with rfl | hi
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [hl.symm]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    · have hi' : k₀ ≠ i := Ne.symm hi
      simp [hi, hi']
  rw [Matrix.sub_apply, hEA, hEA]
  rcases eq_or_ne i k₀ with rfl | hi
  · simp [ulBlock, llBlock]
  · simp [ulBlock, llBlock, hi]

private theorem pivot_to_next_prefix {K : Type u} [Field K] (I : RingWithInvolution K) {m k : ℕ}
    (hk : k < m) (g : hyperbolicUnitarySubgroup I m)
    (hRow : ∀ i j : Fin m, i.val < k → ulBlock g.1.val i j = if i = j then 1 else 0)
    (hCol : ∀ i j : Fin m, k ≤ i.val → j.val < k → ulBlock g.1.val i j = 0)
    (hne : ulBlock g.1.val ⟨k, hk⟩ ⟨k, hk⟩ ≠ 0) :
    ∃ u v : hyperbolicUnitarySubgroup I m,
      u ∈ elemSubgroup I m ∧ v ∈ elemSubgroup I m ∧
      HasIdPrefix (k + 1) (ulBlock (u * g * v).1.val) := by
  set k₀ : Fin m := ⟨k, hk⟩
  set A := ulBlock g.1.val
  let c : Kˣ := Units.mk0 (A k₀ k₀)⁻¹ (inv_ne_zero hne)
  let u₁ := hyperbolicDiagGL I (diagScaleGL k₀ c)
  let g₁ := u₁ * g
  set A₁ := ulBlock g₁.1.val
  have hA₁ (i j : Fin m) : A₁ i j = (if i = k₀ then (c : K) else 1) * A i j := by
    change ulBlock (hyperbolicDiagGL I (diagScaleGL k₀ c) * g).1.val i j = _
    rw [ulBlock_diagGL_mul]; simp [diagScaleGL, Matrix.diagonal_mul, A]
  have hA₁_kk : A₁ k₀ k₀ = 1 := by
    rw [hA₁, ite_true rfl]
    exact inv_mul_cancel₀ hne
  have hA₁_row (i j : Fin m) (hi : i.val < k) : A₁ i j = if i = j then 1 else 0 := by
    have hik : i ≠ k₀ := fun h ↦ by subst h; exact Nat.lt_irrefl k hi
    rw [hA₁, ite_false hik, one_mul, hRow i j hi]
  have hA₁_col (i j : Fin m) (hi : k ≤ i.val) (hj : j.val < k) : A₁ i j = 0 := by
    rw [hA₁, hCol i j hi hj, mul_zero]
  let w : Fin m → K := fun j ↦ if j = k₀ then 0 else -A₁ k₀ j
  let v := hyperbolicDiagGL I (rowShearGL k₀ w (by simp [w]))
  let g₂ := g₁ * v
  set A₂ := ulBlock g₂.1.val
  have hA₂ (i j : Fin m) : A₂ i j = A₁ i j + A₁ i k₀ * w j := by
    change ulBlock (g₁ * hyperbolicDiagGL I (rowShearGL k₀ w _)).1.val i j = _
    rw [ulBlock_mul_diagGL, rowShearGL_val, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
      Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single k₀]
    · simp [A₁]
    · intro l _ hl; simp [hl]
    · intro hk'; exact (hk' (Finset.mem_univ _)).elim
  have hA₂_k0 (j : Fin m) : A₂ k₀ j = if j = k₀ then 1 else 0 := by
    rw [hA₂, hA₁_kk, one_mul]; dsimp only [w]
    by_cases hj : j = k₀ <;> simp [hj, hA₁_kk]
  have hA₂_row (i j : Fin m) (hi : i.val < k) : A₂ i j = if i = j then 1 else 0 := by
    have hik : i ≠ k₀ := fun h ↦ by subst h; exact Nat.lt_irrefl k hi
    rw [hA₂, hA₁_row i k₀ hi, ite_false hik, zero_mul, add_zero, hA₁_row i j hi]
  have hA₂_col (i j : Fin m) (hi : k < i.val) (hj : j.val < k) : A₂ i j = 0 := by
    have hwk : w j = 0 := by
      have hjk : j ≠ k₀ := fun h ↦ by subst h; exact Nat.lt_irrefl k hj
      simp [w, hjk, hA₁_col k₀ j (le_refl k) hj]
    rw [hA₂, hwk, mul_zero, add_zero, hA₁_col i j (le_of_lt hi) hj]
  let uVec : Fin m → K := fun i ↦ if i = k₀ then 0 else -A₂ i k₀
  let u₂ := hyperbolicDiagGL I (colShearGL k₀ uVec (by simp [uVec]))
  refine ⟨u₂ * u₁, v, (elemSubgroup I m).mul_mem (diag_mem_elemSubgroup I _)
    (diag_mem_elemSubgroup I _), diag_mem_elemSubgroup I _, ?_⟩
  have hassoc : (u₂ * u₁) * g * v = u₂ * g₂ := by simp [g₂, g₁, mul_assoc]
  rw [hassoc]
  intro i j hij
  have hA₃ : ulBlock (u₂ * g₂).1.val i j = A₂ i j + uVec i * A₂ k₀ j := by
    change ulBlock (hyperbolicDiagGL I (colShearGL k₀ uVec _) * g₂).1.val i j = _
    rw [ulBlock_diagGL_mul, colShearGL_val, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
      Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single k₀]
    · simp [A₂]
    · intro l _ hl; simp [hl]
    · intro hk'; exact (hk' (Finset.mem_univ _)).elim
  rw [hA₃]
  by_cases hi_lt : i.val < k
  · have hik : i ≠ k₀ := fun h ↦ by subst h; exact Nat.lt_irrefl k hi_lt
    have hu0 : uVec i = 0 := by simp [uVec, hik, hA₂_row i k₀ hi_lt]
    rw [hu0, zero_mul, add_zero, hA₂_row i j hi_lt]
  · by_cases hi_eq : i = k₀
    · rw [hi_eq, hA₂_k0 j]
      by_cases hj : j = k₀ <;> simp [uVec, hj, eq_comm]
    · have hi_gt : k < i.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hi_lt)
        (fun h ↦ hi_eq (Fin.ext h.symm))
      rcases hij with hi_lt1 | hj_lt1
      · omega
      · by_cases hj_eq : j = k₀
        · subst hj_eq; simp [uVec, hi_eq, hA₂_k0 k₀]
        · have hj_lt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj_lt1)
            (fun h ↦ hj_eq (Fin.ext h))
          have hij_ne : i ≠ j := fun h ↦ by subst h; omega
          rw [hA₂_k0 j, ite_false hj_eq, mul_zero, add_zero, hA₂_col i j hi_gt hj_lt,
            ite_false hij_ne]

private theorem exists_elem_idPrefix_step {K : Type u} [Field K] (I : RingWithInvolution K)
    {m k : ℕ} (hk : k < m) (g : hyperbolicUnitarySubgroup I m)
    (hpre : HasIdPrefix k (ulBlock g.1.val)) :
    ∃ u v : hyperbolicUnitarySubgroup I m,
      u ∈ elemSubgroup I m ∧ v ∈ elemSubgroup I m ∧
      HasIdPrefix (k + 1) (ulBlock (u * g * v).1.val) := by
  set k₀ : Fin m := ⟨k, hk⟩
  set A := ulBlock g.1.val
  by_cases hnz : ∃ i₀ j₀ : Fin m, k ≤ i₀.val ∧ k ≤ j₀.val ∧ A i₀ j₀ ≠ 0
  · obtain ⟨i₀, j₀, hi₀, hj₀, hAij⟩ := hnz
    let u₀ := hyperbolicDiagGL I (swapGL (K := K) k₀ i₀)
    let v₀ := hyperbolicDiagGL I (swapGL (K := K) k₀ j₀)
    let g' := u₀ * g * v₀
    have hA' (i j : Fin m) : ulBlock g'.1.val i j =
        A (Equiv.swap k₀ i₀ i) (Equiv.swap k₀ j₀ j) := by
      change ulBlock ((u₀ * g) * v₀).1.val i j = _
      rw [ulBlock_mul_diagGL, mul_swapGL_apply, ulBlock_diagGL_mul, swapGL_mul_apply]
    have hpre' : HasIdPrefix k (ulBlock g'.1.val) := by
      intro i j hij
      have hsi (x : Fin m) (hx : x.val < k) : Equiv.swap k₀ i₀ x = x :=
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; exact Nat.lt_irrefl k hx)
          (fun h ↦ by subst h; omega)
      have hsj (x : Fin m) (hx : x.val < k) : Equiv.swap k₀ j₀ x = x :=
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; exact Nat.lt_irrefl k hx)
          (fun h ↦ by subst h; omega)
      rw [hA']
      rcases hij with hi | hj
      · rw [hsi i hi, hpre i (Equiv.swap k₀ j₀ j) (Or.inl hi)]
        by_cases hjeq : i = j
        · subst hjeq; rw [hsj i hi]
        · have hne' : i ≠ Equiv.swap k₀ j₀ j := fun h0 ↦ hjeq (by
            have := congrArg (Equiv.swap k₀ j₀) h0
            rwa [Equiv.swap_apply_self, hsj i hi] at this)
          simp [hjeq, hne']
      · rw [hsj j hj, hpre (Equiv.swap k₀ i₀ i) j (Or.inr hj)]
        by_cases hieq : i = j
        · subst hieq; rw [hsi i hj]
        · have hne' : Equiv.swap k₀ i₀ i ≠ j := fun h0 ↦ hieq (by
            have := congrArg (Equiv.swap k₀ i₀) h0
            rwa [Equiv.swap_apply_self, hsi j hj] at this)
          simp [hieq, hne']
    have hne' : ulBlock g'.1.val k₀ k₀ ≠ 0 := by
      rw [hA', Equiv.swap_apply_left, Equiv.swap_apply_left]; exact hAij
    obtain ⟨u₁, v₁, hu₁, hv₁, hnext⟩ := pivot_to_next_prefix I hk g'
      (fun i j hi ↦ hpre' i j (Or.inl hi))
      (fun i j hi hj ↦ by
        rw [hpre' i j (Or.inr hj)]
        exact ite_false (fun h ↦ by subst h; omega) _ _)
      hne'
    refine ⟨u₁ * u₀, v₀ * v₁,
      (elemSubgroup I m).mul_mem hu₁ (diag_mem_elemSubgroup I _),
      (elemSubgroup I m).mul_mem (diag_mem_elemSubgroup I _) hv₁, ?_⟩
    have hassoc : (u₁ * u₀) * g * (v₀ * v₁) = u₁ * g' * v₁ := by simp [g', mul_assoc]
    rwa [hassoc]
  · push Not at hnz
    have hA_val (i j : Fin m) : A i j = if i = j ∧ i.val < k then 1 else 0 := by
      by_cases hij_lt : i.val < k ∨ j.val < k
      · rw [hpre i j hij_lt]
        by_cases heq : i = j
        · subst heq; rcases hij_lt with hi | hi <;> simp [hi]
        · simp [heq]
      · push Not at hij_lt
        rw [hnz i j hij_lt.1 hij_lt.2]
        have hfalse : ¬(i = j ∧ i.val < k) := fun ⟨_, hlt⟩ ↦ by omega
        simp [hfalse]
    have hinvA : invConj I A = A := by
      ext i j; simp only [invConj_apply, hA_val]
      by_cases h : j = i ∧ j.val < k
      · rcases h with ⟨rfl, hlt⟩; simp [hlt]
      · have h' : ¬(i = j ∧ i.val < k) := fun ⟨heq, hlt⟩ ↦ h ⟨heq.symm, heq ▸ hlt⟩
        simp [h, h']
    obtain ⟨S₁₁, _, hAC, _, hAD⟩ := unitary_block_relations I g
    set C := llBlock g.1.val
    have hAC_row (i j : Fin m) : (invConj I A * C) i j = if i.val < k then C i j else 0 := by
      rw [hinvA, Matrix.mul_apply]
      by_cases hi : i.val < k
      · rw [Finset.sum_eq_single i]
        · simp [hA_val, hi]
        · intro l _ hl; have hne : i ≠ l := hl.symm; simp [hA_val, hne]
        · intro hi'; exact (hi' (Finset.mem_univ _)).elim
      · simp only [ite_false hi]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hfalse : ¬(i = l ∧ i.val < k) := fun ⟨_, hlt⟩ ↦ hi hlt
        simp [hA_val, hfalse]
    have hC_zero (j i : Fin m) (hj : j.val < k) (hi : k ≤ i.val) : C j i = 0 := by
      have hskew : epsDual I (invConj I A * C) = -(invConj I A * C) := by
        rw [hAC, epsDual_sub, epsDual_epsDual]; abel
      have h0 := congrArg (fun X ↦ X i j) hskew
      simp only [epsDual_apply, Matrix.neg_apply, hAC_row i j, hAC_row j i,
        ite_false (Nat.not_lt.mpr hi), ite_true hj, neg_zero] at h0
      have hsig : I.sigma (C j i) = 0 := by
        have := congrArg (fun x ↦ I.sigma (I.eps : K) * x) h0
        simpa [← mul_assoc, I.sigma_eps_mul_eps] using this
      simpa using congrArg I.sigma hsig
    have hexC : ∃ idx : Fin m, k ≤ idx.val ∧ C idx k₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hk0 := congrArg (fun X ↦ X k₀ k₀) hAD
      have hAD0 : (invConj I A * lrBlock g.1.val) k₀ k₀ = 0 := by
        rw [hinvA, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hf : ¬(k₀ = l ∧ k₀.val < k) := fun ⟨_, hlt⟩ ↦ Nat.lt_irrefl k hlt
        simp [hA_val, hf]
      have hCB0 : (invConj I C * urBlock g.1.val) k₀ k₀ = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hCl : C l k₀ = 0 := by
          by_cases hl : l.val < k
          · exact hC_zero l k₀ hl (le_refl k)
          · exact hall l (Nat.not_lt.mp hl)
        simp [invConj_apply, hCl]
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_true rfl, hAD0, hCB0] at hk0
      simp at hk0
    obtain ⟨idx, hidx, hC_ne⟩ := hexC
    let uSwap := hyperbolicDiagGL I (swapGL (K := K) k₀ idx)
    let g₁ := uSwap * g
    have hA₁_eq : ulBlock g₁.1.val = A := by
      ext i j
      change ulBlock (hyperbolicDiagGL I (swapGL k₀ idx) * g).1.val i j = _
      rw [ulBlock_diagGL_mul, swapGL_mul_apply]
      change A (Equiv.swap k₀ idx i) j = A i j
      rw [hA_val, hA_val]
      by_cases hi : i.val < k
      · have hs : Equiv.swap k₀ idx i = i :=
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; exact Nat.lt_irrefl k hi)
            (fun h ↦ by subst h; omega)
        rw [hs]
      · have hs_ge : ¬(Equiv.swap k₀ idx i).val < k := by
          by_cases hik : i = k₀
          · subst hik; rw [Equiv.swap_apply_left]; omega
          · by_cases hiidx : i = idx
            · subst hiidx; rw [Equiv.swap_apply_right]; exact Nat.lt_irrefl k
            · rw [Equiv.swap_apply_of_ne_of_ne hik hiidx]; exact hi
        simp [hi, hs_ge]
    have hC₁_kk : llBlock g₁.1.val k₀ k₀ = C idx k₀ := by
      change llBlock (hyperbolicDiagGL I (swapGL k₀ idx) * g).1.val k₀ k₀ = _
      rw [llBlock_diagGL_mul, invConj_swapGL, swapGL_mul_apply, Equiv.swap_apply_left]
    let uFlip := hyperbolicCoordFlip I k₀
    let g₂ := uFlip * g₁
    set A₂ := ulBlock g₂.1.val
    have hA₂ (i j : Fin m) : A₂ i j =
        if i = k₀ then llBlock g₁.1.val k₀ j else A i j := by
      change ulBlock (hyperbolicCoordFlip I k₀ * g₁).1.val i j = _
      rw [ulBlock_flip_mul, hA₁_eq]
    let w : Fin m → K := fun l ↦ if l.val < k then -A₂ k₀ l else 0
    let uClear := hyperbolicDiagGL I (rowShearGL k₀ w (by simp [w, k₀]))
    let g₃ := uClear * g₂
    set A₃ := ulBlock g₃.1.val
    have hA₃ (i j : Fin m) : A₃ i j =
        A₂ i j + (if i = k₀ then ∑ l, w l * A₂ l j else 0) := by
      change ulBlock (hyperbolicDiagGL I (rowShearGL k₀ w _) * g₂).1.val i j = _
      rw [ulBlock_diagGL_mul, rowShearGL_val, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
        Matrix.mul_apply]
      congr 1
      by_cases hi : i = k₀
      · subst hi; simp [A₂]
      · simp [hi]
    have hA₃_row (i j : Fin m) (hi : i.val < k) : A₃ i j = if i = j then 1 else 0 := by
      have hik : i ≠ k₀ := fun h ↦ by subst h; exact Nat.lt_irrefl k hi
      rw [hA₃, ite_false hik, add_zero, hA₂, ite_false hik, hA_val]
      by_cases heq : i = j
      · subst heq; simp [hi]
      · simp [heq]
    have hA₃_col (i j : Fin m) (hi : k ≤ i.val) (hj : j.val < k) : A₃ i j = 0 := by
      by_cases hik : i = k₀
      · subst hik
        rw [hA₃, ite_true rfl]
        have hsum : ∑ l, w l * A₂ l j = -A₂ k₀ j := by
          rw [Finset.sum_eq_single j]
          · have hjk : j ≠ k₀ := fun h ↦ by subst h; exact Nat.lt_irrefl k hj
            simp [w, hj, hA₂ j j, hjk, hA_val]
          · intro l _ hlj
            by_cases hl : l.val < k
            · have hlk : l ≠ k₀ := fun h ↦ by subst h; exact Nat.lt_irrefl k hl
              simp [w, hl, hA₂ l j, hlk, hA_val, hlj]
            · simp [w, hl]
          · intro hj'; exact (hj' (Finset.mem_univ _)).elim
        rw [hsum, add_neg_cancel]
      · rw [hA₃, ite_false hik, add_zero, hA₂, ite_false hik, hA_val]
        have hf : ¬(i = j ∧ i.val < k) := fun ⟨_, hlt⟩ ↦ by omega
        simp [hf]
    have hA₃_kk : A₃ k₀ k₀ ≠ 0 := by
      rw [hA₃, ite_true rfl]
      have hsum : ∑ l, w l * A₂ l k₀ = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hl : l.val < k
        · have hlk : l ≠ k₀ := fun h ↦ by subst h; exact Nat.lt_irrefl k hl
          simp [hA₂ l k₀, hlk, hA_val]
        · simp [w, hl]
      rw [hsum, add_zero, hA₂, ite_true rfl, hC₁_kk]; exact hC_ne
    obtain ⟨u₄, v₄, hu₄, hv₄, hnext⟩ := pivot_to_next_prefix I hk g₃ hA₃_row hA₃_col hA₃_kk
    refine ⟨u₄ * uClear * uFlip * uSwap, v₄,
      (elemSubgroup I m).mul_mem
        ((elemSubgroup I m).mul_mem
          ((elemSubgroup I m).mul_mem hu₄ (diag_mem_elemSubgroup I _))
          (flip_mem_elemSubgroup I k₀))
        (diag_mem_elemSubgroup I _),
      hv₄, ?_⟩
    have hassoc : (u₄ * uClear * uFlip * uSwap) * g * v₄ = u₄ * g₃ * v₄ := by
      simp [g₃, g₂, g₁, mul_assoc]
    rwa [hassoc]

private theorem all_mem_elemSubgroup {K : Type u} [Field K] (I : RingWithInvolution K) (m : ℕ)
    (g : hyperbolicUnitarySubgroup I m) : g ∈ elemSubgroup I m := by
  have hiter : ∀ k : ℕ, k ≤ m → ∃ u v : hyperbolicUnitarySubgroup I m,
      u ∈ elemSubgroup I m ∧ v ∈ elemSubgroup I m ∧
      HasIdPrefix k (ulBlock (u * g * v).1.val) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨1, 1, (elemSubgroup I m).one_mem, (elemSubgroup I m).one_mem, ?_⟩
      intro i j hij; rcases hij with h | h <;> omega
    | succ k ih =>
      obtain ⟨u, v, hu, hv, hpre⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨u', v', hu', hv', hnext⟩ :=
        exists_elem_idPrefix_step I (Nat.lt_of_succ_le hk) (u * g * v) hpre
      refine ⟨u' * u, v * v', (elemSubgroup I m).mul_mem hu' hu,
        (elemSubgroup I m).mul_mem hv hv', ?_⟩
      have hassoc : (u' * u) * g * (v * v') = u' * (u * g * v) * v' := by simp [mul_assoc]
      rwa [hassoc]
  obtain ⟨u, v, hu, hv, hfull⟩ := hiter m (le_refl m)
  have h1 : ulBlock (u * g * v).1.val = 1 := by
    ext i j; rw [hfull i j (Or.inl i.isLt), Matrix.one_apply]
  have hmem := mem_elemSubgroup_of_ulBlock_eq_one I (u * g * v) h1
  have heq : g = u⁻¹ * (u * g * v) * v⁻¹ := by group
  rw [heq]
  exact (elemSubgroup I m).mul_mem
    ((elemSubgroup I m).mul_mem ((elemSubgroup I m).inv_mem hu) hmem)
    ((elemSubgroup I m).inv_mem hv)

/-- **Vanishing of Odd Wall $L$-Groups over a Field**: $L_1^h(K, \sigma, \varepsilon) = 0$ for every
field `K` of arbitrary characteristic and arbitrary anti-involution $(\sigma, \varepsilon)$
(Ranicki, *Exact Sequences in the Algebraic Theory of Surgery*, 1981, §1.6). -/
theorem oddWallLGroup_field_subsingleton {K : Type u} [Field K] (I : RingWithInvolution K) :
    Subsingleton (oddWallLGroup .h I) := by
  have hgen0 (F : UnitaryFormation I) : oddWallOf .h F = 0 := by
    rcases F with ⟨m, g⟩
    have hmem := all_mem_elemSubgroup I m g
    refine Subgroup.closure_induction
      (fun x hx ↦ oddWallOf_elementary .h hx)
      (oddWallOf_one .h I m)
      (fun x y _ _ hx hy ↦ by rw [oddWallOf_mul, hx, hy, add_zero])
      (fun x _ hx ↦ by
        have h := oddWallOf_mul .h (I := I) m x⁻¹ x
        rw [inv_mul_cancel, oddWallOf_one, hx, add_zero] at h
        exact h.symm) hmem
  refine ⟨fun a b ↦ ?_⟩
  suffices ∀ z : oddWallLGroup .h I, z = 0 by rw [this a, this b]
  intro z
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  refine FreeAbelianGroup.induction_on w (map_zero _)
    (fun F ↦ hgen0 F)
    (fun F _ ↦ by rw [map_neg]; exact neg_eq_zero.mpr (hgen0 F))
    (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])

instance instSubsingletonOddWallLGroupField {K : Type u} [Field K] (I : RingWithInvolution K) :
    Subsingleton (oddWallLGroup .h I) :=
  oddWallLGroup_field_subsingleton I

end FieldOddVanishing

/-! ### 2. $4$-Periodic Wall Surgery Obstruction Groups $L_n^X(R, \sigma, \varepsilon)$ -/

/-- Mod-`4` dispatch table for $4$-periodic Wall surgery obstruction groups. -/
def wallLGroupMod4 (d : Decoration) {R : Type u} [Ring R]
    (I : RingWithInvolution R) : Fin 4 → Type u
  | ⟨0, _⟩ => evenWallLGroup d I
  | ⟨1, _⟩ => oddWallLGroup d I
  | ⟨2, _⟩ => evenWallLGroup d I.negEps
  | ⟨3, _⟩ => oddWallLGroup d I.negEps
  | ⟨k + 4, hk⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 k) hk)

instance instAddCommGroupWallLGroupMod4 (d : Decoration) {R : Type u} [Ring R]
    (I : RingWithInvolution R) (r : Fin 4) : AddCommGroup (wallLGroupMod4 d I r) :=
  match r with
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup (evenWallLGroup d I))
  | ⟨1, _⟩ => inferInstanceAs (AddCommGroup (oddWallLGroup d I))
  | ⟨2, _⟩ => inferInstanceAs (AddCommGroup (evenWallLGroup d I.negEps))
  | ⟨3, _⟩ => inferInstanceAs (AddCommGroup (oddWallLGroup d I.negEps))
  | ⟨k + 4, hk⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 k) hk)

/-- Congruence of `wallLGroupMod4` along an equality in `Fin 4`. -/
def wallLGroupMod4Congr (d : Decoration) {R : Type u} [Ring R]
    (I : RingWithInvolution R) {a b : Fin 4} (h : a = b) :
    wallLGroupMod4 d I a ≃+ wallLGroupMod4 d I b := by
  subst h; exact AddEquiv.refl _

/-- Residue mod `4` in `Fin 4` of an integer degree `n : ℤ`. -/
def modFourFin (n : ℤ) : Fin 4 :=
  ⟨(n % 4).toNat, by
    have h0 : 0 ≤ n % 4 := Int.emod_nonneg n (by norm_num)
    have h4 : n % 4 < 4 := Int.emod_lt_of_pos n (by norm_num)
    omega⟩

/-- Cyclic shift `+ 2` on `Fin 4`. -/
def shiftTwoFin4 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨k + 4, hk⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 k) hk)

/-- **$4$-Periodic Wall Surgery Obstruction Group** $L_n^X(R, \sigma, \varepsilon)$ for $n \in
\mathbb{Z}$ and $X \in \{s, h, p\}$:
$L_{4k}^X = L_0^X(R, \sigma, \varepsilon)$, $L_{4k+1}^X = L_1^X(R, \sigma, \varepsilon)$,
$L_{4k+2}^X = L_0^X(R, \sigma, -\varepsilon)$, $L_{4k+3}^X = L_1^X(R, \sigma, -\varepsilon)$
(Wall, *Surgery on Compact Manifolds*, Chapters 5–6; Ranicki, *Proc. LMS* 40 (1980), §6). -/
abbrev wallLGroup (d : Decoration) {R : Type u} [Ring R] (I : RingWithInvolution R) (n : ℤ) :
    Type u :=
  wallLGroupMod4 d I (modFourFin n)

/-- **$4$-Periodicity Isomorphism** $L_{n+4}^X(R, \sigma, \varepsilon) \simeq_+
L_n^X(R, \sigma, \varepsilon)$. -/
def wallLGroupPeriodicFourEquiv (d : Decoration) {R : Type u} [Ring R]
    (I : RingWithInvolution R) (n : ℤ) :
    wallLGroup d I (n + 4) ≃+ wallLGroup d I n :=
  wallLGroupMod4Congr d I (by apply Fin.ext; dsimp [modFourFin]; omega)

/-- **$2$-Skew-Periodicity Isomorphism** $L_{n+2}^X(R, \sigma, \varepsilon) \simeq_+
L_n^X(R, \sigma, -\varepsilon)$. -/
def wallLGroupPeriodicTwoEquiv (d : Decoration) {R : Type u} [Ring R]
    (I : RingWithInvolution R) (n : ℤ) :
    wallLGroup d I (n + 2) ≃+ wallLGroup d I.negEps n :=
  have hmod : modFourFin (n + 2) = shiftTwoFin4 (modFourFin n) := by
    have h0 : 0 ≤ n % 4 := Int.emod_nonneg n (by norm_num)
    have h4 : n % 4 < 4 := Int.emod_lt_of_pos n (by norm_num)
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
    · have h2 : (n + 2) % 4 = 2 := by omega
      apply Fin.ext; simp [modFourFin, shiftTwoFin4, h, h2]
    · have h2 : (n + 2) % 4 = 3 := by omega
      apply Fin.ext; simp [modFourFin, shiftTwoFin4, h, h2]
    · have h2 : (n + 2) % 4 = 0 := by omega
      apply Fin.ext; simp [modFourFin, shiftTwoFin4, h, h2]
    · have h2 : (n + 2) % 4 = 1 := by omega
      apply Fin.ext; simp [modFourFin, shiftTwoFin4, h, h2]
  have shiftAux : ∀ r : Fin 4, wallLGroupMod4 d I (shiftTwoFin4 r) ≃+ wallLGroupMod4 d I.negEps r
    | ⟨0, _⟩ => AddEquiv.refl _
    | ⟨1, _⟩ => AddEquiv.refl _
    | ⟨2, _⟩ => by
      change evenWallLGroup d I ≃+ evenWallLGroup d I.negEps.negEps
      rw [I.negEps_negEps]
    | ⟨3, _⟩ => by
      change oddWallLGroup d I ≃+ oddWallLGroup d I.negEps.negEps
      rw [I.negEps_negEps]
    | ⟨k + 4, hk⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 k) hk)
  (wallLGroupMod4Congr d I hmod).trans (shiftAux (modFourFin n))

/-- **$4$-Periodicity and $2$-Skew-Periodicity of Wall $L$-Groups**. -/
theorem wallLGroup_periodic_four (d : Decoration) {R : Type u} [Ring R]
    (I : RingWithInvolution R) (n : ℤ) :
    Nonempty (wallLGroup d I (n + 4) ≃+ wallLGroup d I n) ∧
      Nonempty (wallLGroup d I (n + 2) ≃+ wallLGroup d I.negEps n) :=
  ⟨⟨wallLGroupPeriodicFourEquiv d I n⟩, ⟨wallLGroupPeriodicTwoEquiv d I n⟩⟩

/-- Canonical isomorphism $L_n^s(\mathbb{Z}, \sigma, \varepsilon) \xrightarrow{\sim}
L_n^h(\mathbb{Z}, \sigma, \varepsilon)$ for all $n \in \mathbb{Z}$. -/
def wallLGroupSEquivHInt (I : RingWithInvolution ℤ) (n : ℤ) :
    wallLGroup .s I n ≃+ wallLGroup .h I n :=
  have aux : ∀ r : Fin 4, wallLGroupMod4 .s I r ≃+ wallLGroupMod4 .h I r
    | ⟨0, _⟩ => evenWallSEquivHInt I
    | ⟨1, _⟩ => oddWallSEquivHInt I
    | ⟨2, _⟩ => evenWallSEquivHInt I.negEps
    | ⟨3, _⟩ => oddWallSEquivHInt I.negEps
    | ⟨k + 4, hk⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 k) hk)
  aux (modFourFin n)

theorem wallLGroup_zero_eq (d : Decoration) {R : Type u} [Ring R]
    (I : RingWithInvolution R) :
    wallLGroup d I 0 = evenWallLGroup d I := by
  dsimp only [wallLGroup]
  rw [(by decide : modFourFin 0 = ⟨0, by decide⟩)]; rfl

theorem wallLGroup_two_eq (d : Decoration) {R : Type u} [Ring R]
    (I : RingWithInvolution R) :
    wallLGroup d I 2 = evenWallLGroup d I.negEps := by
  dsimp only [wallLGroup]
  rw [(by decide : modFourFin 2 = ⟨2, by decide⟩)]; rfl

end SurgeryLGroup
