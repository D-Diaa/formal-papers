module

public import PaperLib.RepresentationTheory.Quiver.Brick
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Coxeter.Basic
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Correspondence
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic
public import TauCeti.RepresentationTheory.Quiver.Reflection.Coxeter
public import TauCeti.RepresentationTheory.Quiver.Reflection.DimensionVector
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional

import PaperLib.AlgebraicGeometry.Stability.QuiverKing
import Mathlib.GroupTheory.Coxeter.Length
import TauCeti.GroupTheory.Coxeter.Parabolic
import TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm
import TauCeti.RepresentationTheory.Quiver.Kronecker.Line
import TauCeti.RepresentationTheory.Quiver.Reflection.PositiveRoot

/-!
# Quiver Weyl Groups, Coxeter Positivity, Kac Root Dichotomy, and Gabriel's Bijection

This module develops root-theoretic and representation-theoretic foundations for finite loop-free
quivers `Q`:

1. **Weyl group, Coxeter positivity, and Kac root dichotomy:** `dimVecSupport`,
   `HasConnectedSupport`, `quiverCoxeterMatrix`, `fundamentalSet`, `quiverWeylGroup`, invariance of
   `titsPolarForm` and `titsForm`, Coxeter positivity `f ≤ w f` on the anti-dominant chamber,
   the dichotomy between `positiveRealRoots` and `positiveImaginaryRoots` (partitioned into
   `isotropicRoots` and `anisotropicRoots`), and the equivalence
   `positiveImaginaryRoots Q = ∅ ↔ ∀ v ≥ 0, v ≠ 0 → 0 < titsForm Q v`.
2. **Gabriel's bijection:** identification of `positiveRealRoots Q` for positive definite
   `titsForm Q` and Gabriel's bijection `gabrielEquivPositiveRealRoots`.
3. **Kronecker witness:** the isotropic minimal imaginary root `δ = (1, 1)` on the 2-Kronecker
   quiver `1 ⇉ 2` and the `k`-indexed pairwise non-isomorphic brick family `kroneckerFamilyRep`.
-/

public section

namespace Quiver

open CategoryTheory TauCeti

universe u v w x

/-! ### 1. Quiver Weyl Group, Coxeter Matrix, Root Sets, and Root Dichotomy -/

section RootTheory
variable (Q : Type v)

/-- The support `{i | 0 < d i}` of an integral dimension vector `d : Q → ℤ`. -/
@[expose] def dimVecSupport (d : Q → ℤ) : Set Q := {i | 0 < d i}

variable {Q} in
/-- Membership in `Quiver.dimVecSupport`. -/
@[simp, grind =] theorem mem_dimVecSupport_iff {d : Q → ℤ} {i : Q} :
    i ∈ dimVecSupport Q d ↔ 0 < d i := Iff.rfl

section ConnectedSupport
variable [_root_.Quiver.{w} Q]

/-- Connectedness of `TauCeti.Quiver.underlyingGraph Q` induced on `dimVecSupport Q d`. -/
@[expose] def HasConnectedSupport (d : Q → ℤ) : Prop :=
  ((TauCeti.Quiver.underlyingGraph Q).induce (dimVecSupport Q d)).Connected

/-- Definitional unfolding of `Quiver.HasConnectedSupport`. -/
theorem hasConnectedSupport_def (d : Q → ℤ) :
    HasConnectedSupport Q d =
      ((TauCeti.Quiver.underlyingGraph Q).induce (dimVecSupport Q d)).Connected := rfl

end ConnectedSupport

section CoxeterMatrixDef
variable [_root_.Quiver.{w} Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Coxeter matrix of `Q` (`1` on diagonal, `2` if `0` edges, `3` if `1`, `0` if `≥ 2`). -/
noncomputable def quiverCoxeterMatrix : CoxeterMatrix Q where
  M := Matrix.of fun i j ↦ if i = j then 1 else
    match Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) with | 0 => 2 | 1 => 3 | _ => 0
  isSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, Ne.symm h, ite_false, add_comm]
  diagonal i := by simp
  off_diagonal i j h := by
    simp only [Matrix.of_apply, h, ite_false]
    rcases _ : Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) with _ | _ | _ <;> simp

/-- Off-diagonal entry formula for `quiverCoxeterMatrix`. -/
theorem quiverCoxeterMatrix_off_diagonal {i j : Q} (hij : i ≠ j) :
    quiverCoxeterMatrix Q i j =
      match Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) with | 0 => 2 | 1 => 3 | _ => 0 := by
  change (if i = j then 1 else _) = _
  split_ifs with h
  · exact absurd h hij
  · rcases Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) with _ | _ | _ <;> rfl

end CoxeterMatrixDef

section FundamentalSetDef
variable [_root_.Quiver.{w} Q] [DecidableEq Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The **fundamental set** `F_Q` of nonzero nonnegative connected-support vectors in the
anti-dominant Weyl chamber `(d, α_i)_Q ≤ 0`. -/
@[expose] def fundamentalSet : Set (Q → ℤ) :=
  {d | d ≠ 0 ∧ (∀ i, 0 ≤ d i) ∧ HasConnectedSupport Q d ∧
    ∀ i : Q, titsPolarForm Q d (Pi.single i 1) ≤ 0}

section FundamentalSetLemmas
variable {Q}

/-- Membership characterization of `Quiver.fundamentalSet`. -/
@[simp, grind =] theorem mem_fundamentalSet_iff {d : Q → ℤ} :
    d ∈ fundamentalSet Q ↔
      d ≠ 0 ∧ (∀ i, 0 ≤ d i) ∧ HasConnectedSupport Q d ∧
        ∀ i : Q, titsPolarForm Q d (Pi.single i 1) ≤ 0 := Iff.rfl

/-- **(Root Dichotomy ii-a):** Every vector in `fundamentalSet Q` has nonpositive Tits norm. -/
theorem titsForm_nonpos_of_mem_fundamentalSet {d : Q → ℤ} (hd : d ∈ fundamentalSet Q) :
    titsForm Q d ≤ 0 := by
  obtain ⟨-, hnn, -, hanti⟩ := hd
  have h2 : (2 : ℤ) * titsForm Q d = ∑ i : Q, d i * titsPolarForm Q d (Pi.single i 1) := by
    rw [show 2 * titsForm Q d = titsPolarForm Q d d by rw [titsPolarForm_def, ← titsForm_def]; ring]
    conv_lhs => rhs; rw [show d = ∑ i : Q, d i • Pi.single i (1 : ℤ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul]
  have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hnn i) (hanti i)
  omega

end FundamentalSetLemmas
end FundamentalSetDef

section WeylGroup
variable [_root_.Quiver.{w} Q] [DecidableEq Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  (hloop : ∀ i : Q, IsEmpty (i ⟶ i))

/-- The **quiver Weyl group** `W_Q ≤ Aut_ℤ(ℤ^Q)` generated by the simple vertex reflections. -/
@[expose] noncomputable def quiverWeylGroup : Subgroup ((Q → ℤ) ≃ₗ[ℤ] (Q → ℤ)) :=
  Subgroup.closure (Set.range fun i : Q ↦ vertexReflection Q (h := hloop i))

/-- The **positive real roots** `Δ^+_{re}(Q)` of a finite loop-free quiver `Q`. -/
@[expose] def positiveRealRoots : Set (Q → ℤ) :=
  {d | (∀ i, 0 ≤ d i) ∧ ∃ w ∈ quiverWeylGroup Q hloop, ∃ i : Q, w (Pi.single i 1) = d}

/-- The **positive imaginary roots** `Δ^+_{im}(Q) = W_Q · F_Q`. -/
@[expose] def positiveImaginaryRoots : Set (Q → ℤ) :=
  {d | ∃ w ∈ quiverWeylGroup Q hloop, ∃ f ∈ fundamentalSet Q, w f = d}

/-- The **isotropic roots** `{d ∈ Δ^+_{im}(Q) | q_Q(d) = 0}`. -/
@[expose] def isotropicRoots : Set (Q → ℤ) :=
  {d | d ∈ positiveImaginaryRoots Q hloop ∧ titsForm Q d = 0}

/-- The **anisotropic roots** `{d ∈ Δ^+_{im}(Q) | q_Q(d) < 0}`. -/
@[expose] def anisotropicRoots : Set (Q → ℤ) :=
  {d | d ∈ positiveImaginaryRoots Q hloop ∧ titsForm Q d < 0}

section WeylGroupLemmas
variable {Q}

/-- Every simple reflection `vertexReflection Q` belongs to `quiverWeylGroup Q hloop`. -/
theorem vertexReflection_mem_quiverWeylGroup (i : Q) :
    vertexReflection Q (h := hloop i) ∈ quiverWeylGroup Q hloop :=
  Subgroup.subset_closure ⟨i, rfl⟩

/-- Every element of `quiverWeylGroup Q hloop` preserves `TauCeti.titsPolarForm Q`. -/
theorem titsPolarForm_quiverWeylGroup {hloop : ∀ i : Q, IsEmpty (i ⟶ i)}
    {w : (Q → ℤ) ≃ₗ[ℤ] (Q → ℤ)} (hw : w ∈ quiverWeylGroup Q hloop) (d e : Q → ℤ) :
    titsPolarForm Q (w d) (w e) = titsPolarForm Q d e := by
  induction hw using Subgroup.closure_induction generalizing d e with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx; rw [coe_vertexReflection]
    exact titsPolarForm_vertexPreReflection Q (hloop i) d e
  | one => simp
  | mul _ _ _ _ ihx ihy => simpa [mul_apply_eq_comp] using (ihx _ _).trans (ihy d e)
  | inv x _ ihx => rw [← ihx (x⁻¹ d) (x⁻¹ e)]; simp

/-- Every element of `quiverWeylGroup Q hloop` preserves `TauCeti.titsForm Q`. -/
theorem titsForm_quiverWeylGroup {hloop : ∀ i : Q, IsEmpty (i ⟶ i)}
    {w : (Q → ℤ) ≃ₗ[ℤ] (Q → ℤ)} (hw : w ∈ quiverWeylGroup Q hloop) (d : Q → ℤ) :
    titsForm Q (w d) = titsForm Q d := by
  have hpol := titsPolarForm_quiverWeylGroup hw d d
  rw [titsPolarForm_def, titsPolarForm_def, ← titsForm_def, ← titsForm_def] at hpol; linarith

/-- Membership characterization of `Quiver.positiveRealRoots`. -/
@[simp, grind =] theorem mem_positiveRealRoots_iff {hloop : ∀ i : Q, IsEmpty (i ⟶ i)}
    {d : Q → ℤ} :
    d ∈ positiveRealRoots Q hloop ↔
      (∀ i, 0 ≤ d i) ∧ ∃ w ∈ quiverWeylGroup Q hloop, ∃ i : Q, w (Pi.single i 1) = d := Iff.rfl

/-- Membership characterization of `Quiver.positiveImaginaryRoots`. -/
@[simp, grind =] theorem mem_positiveImaginaryRoots_iff {hloop : ∀ i : Q, IsEmpty (i ⟶ i)}
    {d : Q → ℤ} :
    d ∈ positiveImaginaryRoots Q hloop ↔
      ∃ w ∈ quiverWeylGroup Q hloop, ∃ f ∈ fundamentalSet Q, w f = d := Iff.rfl

/-- Membership characterization of `Quiver.isotropicRoots`. -/
@[simp, grind =] theorem mem_isotropicRoots_iff {hloop : ∀ i : Q, IsEmpty (i ⟶ i)} {d : Q → ℤ} :
    d ∈ isotropicRoots Q hloop ↔ d ∈ positiveImaginaryRoots Q hloop ∧ titsForm Q d = 0 :=
  Iff.rfl

/-- Membership characterization of `Quiver.anisotropicRoots`. -/
@[simp, grind =] theorem mem_anisotropicRoots_iff {hloop : ∀ i : Q, IsEmpty (i ⟶ i)} {d : Q → ℤ} :
    d ∈ anisotropicRoots Q hloop ↔ d ∈ positiveImaginaryRoots Q hloop ∧ titsForm Q d < 0 :=
  Iff.rfl

end WeylGroupLemmas

private theorem vertexReflection_single_pair (i j : Q) (hij : i ≠ j) (a b : ℤ) :
    vertexReflection Q (h := hloop i) (a • Pi.single i 1 + b • Pi.single j 1) =
      ((Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) : ℤ) * b - a) • Pi.single i 1 +
        b • Pi.single j 1 := by
  rw [map_add, map_smul, map_smul, coe_vertexReflection,
    vertexPreReflection_single_self Q (hloop i),
    vertexPreReflection_single_of_ne Q i hij.symm]
  simp only [smul_add, smul_neg, smul_smul]; module

/-- The simple vertex reflections lift to an action of `(quiverCoxeterMatrix Q).Group`. -/
theorem isLiftable_quiverCoxeterMatrix :
    (quiverCoxeterMatrix Q).IsLiftable (fun i : Q ↦ vertexReflection Q (h := hloop i)) := by
  intro i j
  let s : Q → ((Q → ℤ) ≃ₗ[ℤ] (Q → ℤ)) := fun v ↦ vertexReflection Q (h := hloop v)
  have hsq : ∀ v, s v * s v = 1 := fun v ↦ LinearEquiv.ext fun z ↦ by
    dsimp only [s]; rw [mul_apply_eq_comp, FunLike.coe_one_eq_id, id_eq, coe_vertexReflection]
    exact involutive_vertexPreReflection Q (hloop v) z
  by_cases hij : i = j
  · subst hij; simpa using hsq i
  · rw [quiverCoxeterMatrix_off_diagonal Q hij]
    match hc : Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) with
    | 0 =>
      have hc0 : (Fintype.card (i ⟶ j) : ℤ) = 0 ∧ (Fintype.card (j ⟶ i) : ℤ) = 0 := by omega
      have hcomm : s i * s j = s j * s i := LinearEquiv.ext fun z ↦ by
        dsimp only [s]; simp only [mul_apply_eq_comp, coe_vertexReflection,
          vertexPreReflection_apply, map_sub, map_smul, titsPolarForm_single_single, hij,
          Ne.symm hij, ite_false, hc0.1, hc0.2, add_zero, sub_zero, mul_zero]; module
      change (s i * s j) ^ 2 = 1
      rw [pow_two, mul_assoc (s i), ← mul_assoc (s j), ← hcomm, mul_assoc (s i), ← mul_assoc,
        hsq i, hsq j, mul_one]
    | 1 =>
      have hc1 : (Fintype.card (i ⟶ j) : ℤ) + Fintype.card (j ⟶ i) = 1 := by exact_mod_cast hc
      have hbraid : s i * s j * s i = s j * s i * s j := LinearEquiv.ext fun z ↦ by
        have hpol_ij : titsPolarForm Q (Pi.single i 1) (Pi.single j 1) = -1 := by
          rw [titsPolarForm_single_single]; simp only [hij, ite_false]; linarith
        have hpol_ji : titsPolarForm Q (Pi.single j 1) (Pi.single i 1) = -1 := by
          rw [titsPolarForm_comm]; exact hpol_ij
        have hpol_ii := titsPolarForm_single_self_of_isEmpty Q (hloop i)
        have hpol_jj := titsPolarForm_single_self_of_isEmpty Q (hloop j)
        have h1 : (s i * s j * s i) z = z - (titsPolarForm Q (Pi.single i 1) z +
            titsPolarForm Q (Pi.single j 1) z) • (Pi.single i 1 + Pi.single j 1) := by
          dsimp only [s]; simp only [mul_apply_eq_comp, coe_vertexReflection,
            vertexPreReflection_apply, map_sub, map_smul, titsPolarForm_comm, hpol_ii,
            hpol_ij, hpol_ji]; module
        have h2 : (s j * s i * s j) z = z - (titsPolarForm Q (Pi.single i 1) z +
            titsPolarForm Q (Pi.single j 1) z) • (Pi.single i 1 + Pi.single j 1) := by
          dsimp only [s]; simp only [mul_apply_eq_comp, coe_vertexReflection,
            vertexPreReflection_apply, map_sub, map_smul, titsPolarForm_comm, hpol_jj,
            hpol_ij, hpol_ji]; module
        exact h1.trans h2.symm
      calc (s i * s j) ^ 3
        _ = (s i * s j * s i) * (s j * s i * s j) := by rw [pow_succ, pow_two]; simp [mul_assoc]
        _ = s i * s j * (s i * s i) * (s j * s i) := by rw [← hbraid]; simp [mul_assoc]
        _ = 1 := by rw [hsq i, mul_one]; simp only [mul_assoc, ← mul_assoc (s j), hsq j, one_mul,
            hsq i]
    | _ + 2 => simp

private noncomputable abbrev quiverCoxeterHom :
    (quiverCoxeterMatrix Q).Group →* ((Q → ℤ) ≃ₗ[ℤ] (Q → ℤ)) :=
  (quiverCoxeterMatrix Q).toCoxeterSystem.lift
    ⟨fun x ↦ vertexReflection Q (h := hloop x), isLiftable_quiverCoxeterMatrix Q hloop⟩

private theorem alternatingWord_not_rightDescent {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} {m : ℕ} (hm : 0 < m)
    (hred : cs.IsReduced (CoxeterSystem.alternatingWord i j m)) :
    cs.IsRightDescent (cs.wordProd (CoxeterSystem.alternatingWord i j m)) j := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [CoxeterSystem.IsRightDescent, hred.eq, CoxeterSystem.length_alternatingWord,
    CoxeterSystem.alternatingWord_succ, cs.wordProd_concat, cs.simple_mul_simple_cancel_right]
  exact Nat.lt_of_le_of_lt (cs.length_wordProd_le _)
    (by rw [CoxeterSystem.length_alternatingWord]; omega)

private theorem parabolic_pair_extend {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {n m : ℕ} {v : W} {d i' j' : B}
    (hd : d = i' ∨ d = j') (hm : 0 < m) (hn : cs.length v = n + 1)
    (hlen : cs.length (v * cs.simple d) = n) (hnot : ¬ cs.IsRightDescent (v * cs.simple d) d)
    (hred : cs.IsReduced (CoxeterSystem.alternatingWord i' j' m))
    (hprod : v * cs.simple d = cs.wordProd (CoxeterSystem.alternatingWord i' j' m)) :
    cs.IsReduced (CoxeterSystem.alternatingWord j' i' (m + 1)) ∧
      v = cs.wordProd (CoxeterSystem.alternatingWord j' i' (m + 1)) := by
  obtain rfl : d = i' := hd.resolve_right fun h ↦ by
    subst h; exact hnot (hprod ▸ alternatingWord_not_rightDescent cs hm hred)
  have hcat : cs.wordProd (CoxeterSystem.alternatingWord j' d (m + 1)) = v := by
    rw [CoxeterSystem.alternatingWord_succ, cs.wordProd_concat, ← hprod, mul_assoc,
      cs.simple_mul_simple_self, mul_one]
  have hlen_m : n = m := by
    have := hred.eq; rwa [← hprod, hlen, CoxeterSystem.length_alternatingWord] at this
  exact ⟨by change cs.length _ = _; rw [hcat, hn, CoxeterSystem.length_alternatingWord, ← hlen_m],
    hcat.symm⟩

private theorem parabolic_pair_alternatingWord {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) :
    ∀ (n : ℕ) (v : W), v ∈ cs.parabolic {i, j} → cs.length v = n →
      v = 1 ∨ ∃ m : ℕ, 0 < m ∧
        ((cs.IsReduced (CoxeterSystem.alternatingWord i j m) ∧
            v = cs.wordProd (CoxeterSystem.alternatingWord i j m)) ∨
         (cs.IsReduced (CoxeterSystem.alternatingWord j i m) ∧
            v = cs.wordProd (CoxeterSystem.alternatingWord j i m)))
  | 0, v, _, hn => Or.inl (cs.length_eq_zero_iff.mp hn)
  | n + 1, v, hv, hn => by
    obtain ⟨d, hd, hdesc⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one hv
      (fun h ↦ by simp [h] at hn)
    have hlen : cs.length (v * cs.simple d) = n := by have := cs.isRightDescent_iff.mp hdesc; omega
    have hnot := (cs.isRightDescent_iff_not_isRightDescent_mul).mp hdesc
    rcases parabolic_pair_alternatingWord cs hij n (v * cs.simple d)
        (mul_mem hv (cs.simple_mem_parabolic hd)) hlen with
      h1 | ⟨m, hm, ⟨hred, hprod⟩ | ⟨hred, hprod⟩⟩
    · have hveq : v = cs.simple d := by simpa using congrArg (· * cs.simple d) h1
      rcases Set.mem_insert_iff.mp hd with rfl | rfl
      · exact Or.inr ⟨1, Nat.one_pos, Or.inr ⟨by change cs.length (cs.wordProd [d]) = 1; simp,
          by simp [CoxeterSystem.alternatingWord, hveq]⟩⟩
      · exact Or.inr ⟨1, Nat.one_pos, Or.inl ⟨by change cs.length (cs.wordProd [d]) = 1; simp,
          by simp [CoxeterSystem.alternatingWord, hveq]⟩⟩
    · exact Or.inr ⟨m + 1, Nat.succ_pos m,
        Or.inr (parabolic_pair_extend cs (Set.mem_insert_iff.mp hd) hm hn hlen hnot hred hprod)⟩
    · exact Or.inr ⟨m + 1, Nat.succ_pos m, Or.inl
        (parabolic_pair_extend cs (Set.mem_insert_iff.mp hd).symm hm hn hlen hnot hred hprod)⟩

private theorem alternatingWord_nonneg_of_two_le {i j : Q} (hij : i ≠ j)
    (hc : 2 ≤ Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i)) :
    ∀ m : ℕ, ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ (if Even m then b ≤ a else a ≤ b) ∧
      quiverCoxeterHom Q hloop ((quiverCoxeterMatrix Q).toCoxeterSystem.wordProd
        (CoxeterSystem.alternatingWord i j m)) (Pi.single i 1) =
        a • Pi.single i 1 + b • Pi.single j 1
  | 0 => ⟨1, 0, zero_le_one, le_rfl, by simp, by simp [CoxeterSystem.alternatingWord]⟩
  | m + 1 => by
    obtain ⟨a, b, ha, hb, hcmp, hvec⟩ := alternatingWord_nonneg_of_two_le hij hc m
    let cs := (quiverCoxeterMatrix Q).toCoxeterSystem
    rw [CoxeterSystem.alternatingWord_succ']; by_cases hev : Even m
    · simp only [hev, ↓reduceIte] at hcmp ⊢
      have hc' : (2 : ℤ) ≤ Fintype.card (j ⟶ i) + Fintype.card (i ⟶ j) := by
        rw [add_comm]; exact_mod_cast hc
      have hge : a ≤ (Fintype.card (j ⟶ i) + Fintype.card (i ⟶ j) : ℤ) * a - b := by nlinarith
      refine ⟨a, _, ha, ha.trans hge,
        by simp [Nat.not_even_iff_odd.mpr (Even.add_one hev), hge], ?_⟩
      rw [cs.wordProd_cons, map_mul, mul_apply_eq_comp, cs.lift_apply_simple, hvec]
      simpa only [add_comm (a • Pi.single i 1), add_comm (Fintype.card (j ⟶ i) : ℤ)] using
        vertexReflection_single_pair Q hloop j i hij.symm b a
    · simp only [hev, ↓reduceIte] at hcmp ⊢
      have hc' : (2 : ℤ) ≤ Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) := by exact_mod_cast hc
      have hge : b ≤ (Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) : ℤ) * b - a := by nlinarith
      refine ⟨_, b, hb.trans hge, hb, by simp [(Nat.not_even_iff_odd.mp hev).add_one, hge], ?_⟩
      rw [cs.wordProd_cons, map_mul, mul_apply_eq_comp, cs.lift_apply_simple, hvec]
      exact vertexReflection_single_pair Q hloop i j hij a b

private theorem parabolic_pair_root_nonneg {i j : Q} (hij : i ≠ j)
    {v : (quiverCoxeterMatrix Q).Group}
    (hv : v ∈ (quiverCoxeterMatrix Q).toCoxeterSystem.parabolic {i, j})
    (hdesc : ¬ (quiverCoxeterMatrix Q).toCoxeterSystem.IsRightDescent v i) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧
      quiverCoxeterHom Q hloop v (Pi.single i 1) = a • Pi.single i 1 + b • Pi.single j 1 := by
  let cs := (quiverCoxeterMatrix Q).toCoxeterSystem
  rcases parabolic_pair_alternatingWord cs hij (cs.length v) v hv rfl with
    rfl | ⟨m, hm, ⟨hred, hprod⟩ | ⟨hred, hprod⟩⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, by simp⟩
  · have hred1 : cs.IsReduced (CoxeterSystem.alternatingWord j i (m + 1)) := by
      rw [CoxeterSystem.alternatingWord_succ]
      change cs.length (cs.wordProd ((CoxeterSystem.alternatingWord i j m).concat i)) = _
      rw [cs.wordProd_concat, ← hprod, cs.not_isRightDescent_iff.mp hdesc, hprod, hred.eq,
        CoxeterSystem.length_alternatingWord, List.length_concat,
        CoxeterSystem.length_alternatingWord]
    have hM := quiverCoxeterMatrix_off_diagonal Q hij.symm
    match hc : Fintype.card (j ⟶ i) + Fintype.card (i ⟶ j) with
    | 0 =>
      have hm2 : ¬ (m + 1 > quiverCoxeterMatrix Q j i) := fun hgt ↦
        cs.not_isReduced_alternatingWord j i (by rw [hM, hc]; decide) hgt hred1
      obtain rfl : m = 1 := by simp only [hM, hc] at hm2; omega
      have hv_eq : v = cs.simple j := by simpa [CoxeterSystem.alternatingWord] using hprod
      have hc0 : (Fintype.card (j ⟶ i) : ℤ) + Fintype.card (i ⟶ j) = 0 := by exact_mod_cast hc
      refine ⟨1, 0, zero_le_one, le_rfl, ?_⟩
      rw [hv_eq, cs.lift_apply_simple]
      simpa [hc0] using vertexReflection_single_pair Q hloop j i hij.symm 0 1
    | 1 =>
      have hm3 : ¬ (m + 1 > quiverCoxeterMatrix Q j i) := fun hgt ↦
        cs.not_isReduced_alternatingWord j i (by rw [hM, hc]; decide) hgt hred1
      have hm12 : m = 1 ∨ m = 2 := by simp only [hM, hc] at hm3; omega
      have hc1 : (Fintype.card (j ⟶ i) : ℤ) + Fintype.card (i ⟶ j) = 1 := by exact_mod_cast hc
      have h1 := vertexReflection_single_pair Q hloop j i hij.symm 0 1
      simp only [zero_smul, zero_add, hc1, mul_one, sub_zero, one_smul] at h1
      rcases hm12 with rfl | rfl
      · have hv_eq : v = cs.simple j := by simpa [CoxeterSystem.alternatingWord] using hprod
        exact ⟨1, 1, zero_le_one, zero_le_one,
          by rw [hv_eq, cs.lift_apply_simple, h1, add_comm]; simp only [one_smul]⟩
      · have hv_eq : v = cs.simple i * cs.simple j := by
          simpa [CoxeterSystem.alternatingWord, cs.wordProd_cons] using hprod
        have h2 := vertexReflection_single_pair Q hloop i j hij 1 1
        simp only [add_comm (Fintype.card (i ⟶ j) : ℤ), hc1, one_mul, sub_self,
          zero_smul, zero_add, one_smul] at h2
        exact ⟨0, 1, le_rfl, zero_le_one, by
          rw [hv_eq, map_mul, mul_apply_eq_comp, cs.lift_apply_simple, cs.lift_apply_simple,
            h1, add_comm, h2, zero_smul, zero_add, one_smul]⟩
    | _ + 2 =>
      obtain ⟨a, b, ha, hb, -, hvec⟩ :=
        alternatingWord_nonneg_of_two_le Q hloop hij (by rw [add_comm, hc]; omega) m
      exact ⟨a, b, ha, hb, hprod ▸ hvec⟩
  · exact absurd (hprod ▸ alternatingWord_not_rightDescent cs hm hred) hdesc

private theorem coxeter_root_nonneg_of_not_isRightDescent :
    ∀ (n : ℕ) (u : (quiverCoxeterMatrix Q).Group) (i : Q),
      (quiverCoxeterMatrix Q).toCoxeterSystem.length u = n →
      ¬ (quiverCoxeterMatrix Q).toCoxeterSystem.IsRightDescent u i →
      0 ≤ quiverCoxeterHom Q hloop u (Pi.single i 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u i hu hdesc
    let cs := (quiverCoxeterMatrix Q).toCoxeterSystem
    by_cases hu1 : u = 1
    · subst hu1; rw [map_one]; intro v
      rw [Pi.zero_apply, FunLike.coe_one_eq_id, id_eq, Pi.single_apply]; split_ifs <;> simp
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hu1
      have hij : i ≠ j := fun h ↦ hdesc (h ▸ hj)
      obtain ⟨⟨m, v⟩, ⟨hm, hv, rfl⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul {i, j} u
      have hv1 : v ≠ 1 := fun h ↦
        (cs.isMinimalCosetRep_iff.mp hm j (by simp)) (by simpa [h] using hj)
      have hlen : cs.length (m * v) = cs.length m + cs.length v :=
        cs.length_mul_of_isMinimalCosetRep hm hv
      have hm_lt : cs.length m < n := by
        dsimp only at hu hlen; rw [← hu, hlen]
        have : 0 < cs.length v := Nat.pos_of_ne_zero fun h0 ↦ hv1 (cs.length_eq_zero_iff.mp h0)
        omega
      have hvi : ¬ cs.IsRightDescent v i := fun hvd ↦ hdesc <| by
        rw [CoxeterSystem.IsRightDescent, mul_assoc, hlen, cs.length_mul_of_isMinimalCosetRep hm
          (mul_mem hv (cs.simple_mem_parabolic (by simp)))]
        exact Nat.add_lt_add_left hvd _
      obtain ⟨a, b, ha, hb, hvvec⟩ := parabolic_pair_root_nonneg Q hloop hij hv hvi
      have hmi := ih (cs.length m) hm_lt m i rfl (cs.isMinimalCosetRep_iff.mp hm i (by simp))
      have hmj := ih (cs.length m) hm_lt m j rfl (cs.isMinimalCosetRep_iff.mp hm j (by simp))
      rw [map_mul, mul_apply_eq_comp, hvvec, map_add, map_smul, map_smul]
      intro z; have h1 := hmi z; have h2 := hmj z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢; nlinarith

private theorem coxeter_le_apply_of_titsPolarForm_nonpos :
    ∀ (n : ℕ) (w : (quiverCoxeterMatrix Q).Group) {f : Q → ℤ},
      (quiverCoxeterMatrix Q).toCoxeterSystem.length w = n →
      (∀ i : Q, titsPolarForm Q f (Pi.single i 1) ≤ 0) →
      f ≤ quiverCoxeterHom Q hloop w f
  | 0, w, _, hw, _ => by
    obtain rfl : w = 1 := (quiverCoxeterMatrix Q).toCoxeterSystem.length_eq_zero_iff.mp hw; simp
  | n + 1, w, f, hw, hf => by
    let cs := (quiverCoxeterMatrix Q).toCoxeterSystem
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one (w := w) fun h ↦ by
      rw [h, CoxeterSystem.length_one] at hw; exact Nat.succ_ne_zero _ hw.symm
    let u := w * cs.simple i
    have hu_len : cs.length u = n := by
      have h' := cs.isRightDescent_iff.mp hi
      change cs.length w = n + 1 at hw; change cs.length u = n; dsimp only [u]; omega
    have hpos := coxeter_root_nonneg_of_not_isRightDescent Q hloop n u i hu_len
      (cs.isRightDescent_iff_not_isRightDescent_mul.mp hi)
    have hIH := coxeter_le_apply_of_titsPolarForm_nonpos n u hu_len hf
    have hstep : quiverCoxeterHom Q hloop w f =
        quiverCoxeterHom Q hloop u f + (-titsPolarForm Q f (Pi.single i 1)) •
          quiverCoxeterHom Q hloop u (Pi.single i 1) := by
      rw [show w = u * cs.simple i by simp [u, mul_assoc], map_mul, mul_apply_eq_comp,
        cs.lift_apply_simple, coe_vertexReflection, vertexPreReflection_apply,
        titsPolarForm_comm Q f (Pi.single i 1), sub_eq_add_neg, ← neg_smul, map_add, map_smul]
    rw [hstep]; intro z; have h1 := hIH z; have h2 := hpos z; simp only [Pi.zero_apply] at h2
    have h3 : 0 ≤ -titsPolarForm Q f (Pi.single i 1) := neg_nonneg.mpr (hf i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith

section DichotomyParts
variable {Q}

/-- Every `w ∈ quiverWeylGroup Q hloop` satisfies `f ≤ w f` in the anti-dominant chamber. -/
theorem le_apply_of_mem_quiverWeylGroup {hloop : ∀ i : Q, IsEmpty (i ⟶ i)}
    {w : (Q → ℤ) ≃ₗ[ℤ] (Q → ℤ)} (hw : w ∈ quiverWeylGroup Q hloop) {f : Q → ℤ}
    (hf : ∀ i : Q, titsPolarForm Q f (Pi.single i 1) ≤ 0) : f ≤ w f := by
  have hrange : quiverWeylGroup Q hloop ≤ (quiverCoxeterHom Q hloop).range := by
    rw [quiverWeylGroup, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨(quiverCoxeterMatrix Q).toCoxeterSystem.simple i,
      (quiverCoxeterMatrix Q).toCoxeterSystem.lift_apply_simple _ i⟩
  obtain ⟨u, rfl⟩ := hrange hw
  exact coxeter_le_apply_of_titsPolarForm_nonpos Q hloop _ u rfl hf

/-- **(Root Dichotomy i):** Every positive real root `d ∈ positiveRealRoots Q hloop` has Tits
norm `1`. -/
theorem titsForm_eq_one_of_mem_positiveRealRoots {hloop : ∀ i : Q, IsEmpty (i ⟶ i)}
    {d : Q → ℤ} (hd : d ∈ positiveRealRoots Q hloop) :
    titsForm Q d = 1 := by
  obtain ⟨-, w, hw, i, rfl⟩ := hd
  rw [titsForm_quiverWeylGroup hw, titsForm_single_of_isEmpty Q (hloop i)]

/-- Every positive real root is nonzero. -/
theorem ne_zero_of_mem_positiveRealRoots {hloop : ∀ i : Q, IsEmpty (i ⟶ i)}
    {d : Q → ℤ} (hd : d ∈ positiveRealRoots Q hloop) : d ≠ 0 :=
  fun h0 ↦ one_ne_zero (α := ℤ)
    (by simpa [h0] using (titsForm_eq_one_of_mem_positiveRealRoots hd).symm)

/-- **(Root Dichotomy ii-b):** Every positive imaginary root is nonzero and nonnegative. -/
theorem nonneg_and_ne_zero_of_mem_positiveImaginaryRoots {hloop : ∀ i : Q, IsEmpty (i ⟶ i)}
    {d : Q → ℤ} (hd : d ∈ positiveImaginaryRoots Q hloop) : (∀ i, 0 ≤ d i) ∧ d ≠ 0 := by
  obtain ⟨w, hw, f, hf, rfl⟩ := hd
  have hle : f ≤ w f := le_apply_of_mem_quiverWeylGroup hw hf.2.2.2
  refine ⟨fun i ↦ (hf.2.1 i).trans (hle i), fun hw0 ↦ hf.1 (funext fun i ↦ ?_)⟩
  have := hle i; rw [hw0, Pi.zero_apply] at this; exact le_antisymm this (hf.2.1 i)

/-- **(Root Dichotomy ii-c):** Every positive imaginary root has nonpositive Tits norm. -/
theorem titsForm_nonpos_of_mem_positiveImaginaryRoots {hloop : ∀ i : Q, IsEmpty (i ⟶ i)}
    {d : Q → ℤ} (hd : d ∈ positiveImaginaryRoots Q hloop) : titsForm Q d ≤ 0 := by
  obtain ⟨w, hw, f, hf, rfl⟩ := hd
  rw [titsForm_quiverWeylGroup hw]; exact titsForm_nonpos_of_mem_fundamentalSet hf

end DichotomyParts

/-- **(Root Dichotomy iii):** Positive real roots and positive imaginary roots are disjoint. -/
theorem disjoint_positiveRealRoots_positiveImaginaryRoots :
    Disjoint (positiveRealRoots Q hloop) (positiveImaginaryRoots Q hloop) :=
  Set.disjoint_left.mpr fun _ hre him ↦ by
    have := titsForm_eq_one_of_mem_positiveRealRoots hre
    have := titsForm_nonpos_of_mem_positiveImaginaryRoots him; omega

/-- The isotropic and anisotropic imaginary roots cover `positiveImaginaryRoots Q hloop`. -/
theorem isotropicRoots_union_anisotropicRoots :
    isotropicRoots Q hloop ∪ anisotropicRoots Q hloop = positiveImaginaryRoots Q hloop := by
  ext d; simp only [Set.mem_union, mem_isotropicRoots_iff, mem_anisotropicRoots_iff]
  refine ⟨by rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd, fun hd ↦ ?_⟩
  rcases lt_or_eq_of_le (titsForm_nonpos_of_mem_positiveImaginaryRoots hd) with hlt | heq
  · exact Or.inr ⟨hd, hlt⟩
  · exact Or.inl ⟨hd, heq⟩

/-- Isotropic and anisotropic roots are disjoint. -/
theorem disjoint_isotropicRoots_anisotropicRoots :
    Disjoint (isotropicRoots Q hloop) (anisotropicRoots Q hloop) :=
  Set.disjoint_left.mpr fun _ ⟨_, h0⟩ ⟨_, hlt⟩ ↦ by omega

private theorem titsPolarForm_nonpos_of_minHeight (hloop : ∀ i : Q, IsEmpty (i ⟶ i))
    {u : Q → ℤ} (hu_nn : ∀ i, 0 ≤ u i) (hu_nz : u ≠ 0) (hu_np : titsForm Q u ≤ 0)
    (hmin : ∀ u' : Q → ℤ, (∀ i, 0 ≤ u' i) → u' ≠ 0 → titsForm Q u' ≤ 0 →
      ∑ i : Q, (u i).toNat ≤ ∑ i : Q, (u' i).toNat) :
    ∀ i : Q, titsPolarForm Q u (Pi.single i 1) ≤ 0 := by
  intro i; by_contra hpos; push Not at hpos
  have hpol_comm := titsPolarForm_comm Q (Pi.single i 1) u
  let s := vertexReflection Q (h := hloop i) u
  have hs_eq : ∀ j : Q, j ≠ i → s j = u j := fun j hj ↦ by
    dsimp only [s]; rw [coe_vertexReflection]; exact vertexPreReflection_apply_of_ne Q i u hj
  have hs_i : s i = u i - titsPolarForm Q (Pi.single i 1) u := by
    dsimp only [s]; rw [coe_vertexReflection, vertexPreReflection_apply]; simp
  have hs_form : titsForm Q s = titsForm Q u := by
    dsimp only [s]; rw [coe_vertexReflection]
    exact titsForm_vertexPreReflection Q (hloop i) u
  by_cases hsi : 0 ≤ s i
  · have hs_nn : ∀ j, 0 ≤ s j := fun j ↦ by
      by_cases hj : j = i
      · subst hj; exact hsi
      · rw [hs_eq j hj]; exact hu_nn j
    have hs_nz : s ≠ 0 := fun h0 ↦ hu_nz <|
      (involutive_vertexPreReflection Q (hloop i) u).symm.trans
        (by simpa [s, coe_vertexReflection] using congrArg (vertexPreReflection Q i) h0)
    have := hmin s hs_nn hs_nz (hs_form.symm ▸ hu_np)
    have : ∑ j : Q, (s j).toNat < ∑ j : Q, (u j).toNat := Finset.sum_lt_sum (fun j _ ↦ by
      by_cases hj : j = i
      · subst hj; omega
      · rw [hs_eq j hj]) ⟨i, Finset.mem_univ i, by omega⟩
    omega
  · push Not at hsi
    have hui_pos : 0 < u i := by
      by_contra hui0
      have hpol_le : titsPolarForm Q (Pi.single i 1) u ≤ 0 := by
        rw [titsPolarForm_single_left, le_antisymm (by omega) (hu_nn i), mul_zero, zero_sub]
        exact neg_nonpos.mpr (Finset.sum_nonneg fun w _ ↦
          mul_nonneg (Int.natCast_nonneg _) (hu_nn w))
      omega
    let r := u - u i • Pi.single i 1
    have hupd : titsForm Q r = titsForm Q u + u i * s i := by
      rw [show r = u - u i • Pi.single i 1 from rfl, titsForm_sub, QuadraticMap.map_smul,
        titsForm_single_of_isEmpty Q (hloop i), smul_eq_mul, map_smul,
        smul_eq_mul, titsPolarForm_comm Q, hs_i]; ring
    have hr_form : titsForm Q r < 0 := by nlinarith
    have := hmin r (fun j ↦ by by_cases hj : j = i <;> [subst hj; skip] <;> simp [r, hu_nn j, *])
      (fun h0 ↦ by rw [h0, map_zero] at hr_form; omega) hr_form.le
    have : ∑ j : Q, (r j).toNat < ∑ j : Q, (u j).toNat := Finset.sum_lt_sum (fun j _ ↦ by
      by_cases hj : j = i
      · subst hj; simp [r]
      · simp [r, hj]) ⟨i, Finset.mem_univ i, by simp [r]; omega⟩
    omega

omit [DecidableEq Q] in
private theorem eulerForm_eq_zero_of_disjoint_support {a b : Q → ℤ}
    (hdiag : ∀ v : Q, a v * b v = 0) (hcross : ∀ u v : Q, (u ⟶ v) → a u * b v = 0) :
    eulerForm Q a b = 0 := by
  rw [eulerForm_eq_sum_card, Finset.sum_eq_zero fun v _ ↦ hdiag v, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hne : IsEmpty (u ⟶ v)
  · simp [Fintype.card_eq_zero]
  · obtain ⟨e⟩ := not_isEmpty_iff.mp hne; rw [hcross u v e, mul_zero]

omit [DecidableEq Q] in
private theorem hasConnectedSupport_of_minHeight (hloop : ∀ i : Q, IsEmpty (i ⟶ i))
    {u : Q → ℤ} (hu_nn : ∀ i, 0 ≤ u i) (hu_nz : u ≠ 0) (hu_np : titsForm Q u ≤ 0)
    (hmin : ∀ u' : Q → ℤ, (∀ i, 0 ≤ u' i) → u' ≠ 0 → titsForm Q u' ≤ 0 →
      ∑ i : Q, (u i).toNat ≤ ∑ i : Q, (u' i).toNat) : HasConnectedSupport Q u := by
  classical
  rw [hasConnectedSupport_def]; by_contra hnc
  obtain ⟨x₀, hx₀⟩ : (dimVecSupport Q u).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    refine hu_nz (funext fun i ↦ le_antisymm ?_ (hu_nn i))
    by_contra hgt; exact hempty.subset (show i ∈ dimVecSupport Q u by simpa using hgt)
  let Gind := (TauCeti.Quiver.underlyingGraph Q).induce (dimVecSupport Q u)
  let _ : Nonempty (dimVecSupport Q u) := ⟨⟨x₀, hx₀⟩⟩
  have hnot_all : ¬ ∀ y : dimVecSupport Q u, Gind.Reachable ⟨x₀, hx₀⟩ y := fun h ↦
    hnc ⟨fun a b ↦ (h a).symm.trans (h b)⟩
  push Not at hnot_all; obtain ⟨y₀, hy₀⟩ := hnot_all
  let C : Set Q := {i | ∃ hi : i ∈ dimVecSupport Q u, Gind.Reachable ⟨x₀, hx₀⟩ ⟨i, hi⟩}
  let u₁ : Q → ℤ := fun i ↦ if i ∈ C then u i else 0
  let u₂ : Q → ℤ := fun i ↦ if i ∉ C then u i else 0
  have hx₀C : x₀ ∈ C := ⟨hx₀, SimpleGraph.Reachable.rfl⟩
  have hy₀nC : y₀.1 ∉ C := fun ⟨_, hr⟩ ↦ hy₀ hr
  have h_orth : ∀ a b : Q, (a ⟶ b) → u₁ a * u₂ b = 0 ∧ u₂ a * u₁ b = 0 := fun a b e ↦ by
    by_cases hab : a = b
    · subst hab; exact (hloop a).elim e
    · have hadj := TauCeti.Quiver.underlyingGraph_adj_of_hom e hab
      constructor <;> by_contra hne
      · obtain ⟨ha, hr⟩ : a ∈ C := by by_contra h; exact left_ne_zero_of_mul hne (by simp [u₁, h])
        have hbC : b ∉ C := by by_contra h; exact right_ne_zero_of_mul hne (by simp [u₂, h])
        have hbu : b ∈ dimVecSupport Q u := by
          have hub : u b ≠ 0 := fun h0 ↦ right_ne_zero_of_mul hne (by simp [u₂, hbC, h0])
          have := hu_nn b; change 0 < u b; omega
        exact hbC ⟨hbu, hr.trans (SimpleGraph.Adj.reachable (hadj : Gind.Adj ⟨a, ha⟩ ⟨b, hbu⟩))⟩
      · have haC : a ∉ C := by by_contra h; exact left_ne_zero_of_mul hne (by simp [u₂, h])
        obtain ⟨hb, hr⟩ : b ∈ C := by by_contra h; exact right_ne_zero_of_mul hne (by simp [u₁, h])
        have hau : a ∈ dimVecSupport Q u := by
          have hua : u a ≠ 0 := fun h0 ↦ left_ne_zero_of_mul hne (by simp [u₂, haC, h0])
          have := hu_nn a; change 0 < u a; omega
        exact haC ⟨hau, hr.trans
          (SimpleGraph.Adj.reachable (hadj.symm : Gind.Adj ⟨b, hb⟩ ⟨a, hau⟩))⟩
  have hdiag : ∀ v : Q, u₁ v * u₂ v = 0 := fun v ↦ by dsimp [u₁, u₂]; split_ifs <;> simp
  have hsplit_form : titsForm Q u = titsForm Q u₁ + titsForm Q u₂ := by
    rw [show u = u₁ + u₂ from funext fun i ↦ by dsimp [u₁, u₂]; split_ifs <;> omega,
      titsForm_add, titsPolarForm_def,
      eulerForm_eq_zero_of_disjoint_support Q hdiag fun a b e ↦ (h_orth a b e).1,
      eulerForm_eq_zero_of_disjoint_support Q (fun v ↦ by rw [mul_comm]; exact hdiag v)
        fun a b e ↦ (h_orth a b e).2, add_zero, add_zero]
  rcases le_or_gt (titsForm Q u₁) 0 with hnp1 | hpos1
  · refine absurd (hmin u₁ (fun i ↦ by dsimp [u₁]; by_cases h : i ∈ C <;> simp [h, hu_nn i])
      (fun h0 ↦ by have := congrFun h0 x₀; dsimp [u₁] at this; simp [hx₀C] at this
                   have : 0 < u x₀ := hx₀; omega) hnp1)
      (Nat.not_le_of_lt <| Finset.sum_lt_sum (fun j _ ↦ by dsimp [u₁]; split_ifs <;> simp)
        ⟨y₀.1, Finset.mem_univ _, by dsimp [u₁]; simp [hy₀nC]; have : 0 < u y₀.1 := y₀.2; omega⟩)
  · refine absurd (hmin u₂ (fun i ↦ by dsimp [u₂]; by_cases h : i ∉ C <;> simp [h, hu_nn i])
      (fun h0 ↦ by have := congrFun h0 y₀.1; dsimp [u₂] at this; simp [hy₀nC] at this
                   have : 0 < u y₀.1 := y₀.2; omega) (by omega))
      (Nat.not_le_of_lt <| Finset.sum_lt_sum (fun j _ ↦ by dsimp [u₂]; split_ifs <;> simp)
        ⟨x₀, Finset.mem_univ _, by dsimp [u₂]; simp [hx₀C]; have : 0 < u x₀ := hx₀; omega⟩)

/-- **(Root Dichotomy iv):** A finite loop-free quiver has no positive imaginary roots if and only
if `titsForm Q` is strictly positive on every nonzero nonnegative vector. -/
theorem positiveImaginaryRoots_eq_empty_iff :
    positiveImaginaryRoots Q hloop = ∅ ↔
      ∀ v : Q → ℤ, (∀ i, 0 ≤ v i) → v ≠ 0 → 0 < titsForm Q v := by
  classical
  constructor
  · intro hempty v hv_nn hv_nz; by_contra hle; push Not at hle
    let ht : (Q → ℤ) → ℕ := fun u ↦ ∑ i : Q, (u i).toNat
    have hex : ∃ n : ℕ, ∃ u : Q → ℤ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧ titsForm Q u ≤ 0 ∧ ht u = n :=
      ⟨ht v, v, hv_nn, hv_nz, hle, rfl⟩
    obtain ⟨u, hu_nn, hu_nz, hu_np, hu_ht⟩ := Nat.find_spec hex
    have hmin : ∀ u' : Q → ℤ, (∀ i, 0 ≤ u' i) → u' ≠ 0 → titsForm Q u' ≤ 0 →
        ∑ i : Q, (u i).toNat ≤ ∑ i : Q, (u' i).toNat := fun u' h1 h2 h3 ↦ by
      have hle' : Nat.find hex ≤ ht u' := Nat.find_le ⟨u', h1, h2, h3, rfl⟩
      dsimp only [ht] at hu_ht hle'; omega
    have hmem : u ∈ positiveImaginaryRoots Q hloop :=
      ⟨1, one_mem _, u, ⟨hu_nz, hu_nn,
        hasConnectedSupport_of_minHeight Q hloop hu_nn hu_nz hu_np hmin,
        titsPolarForm_nonpos_of_minHeight Q hloop hu_nn hu_nz hu_np hmin⟩, rfl⟩
    rw [hempty] at hmem; exact hmem
  · intro hpos; ext d; simp only [Set.mem_empty_iff_false, iff_false]; intro hd
    obtain ⟨hnn, hnz⟩ := nonneg_and_ne_zero_of_mem_positiveImaginaryRoots hd
    have := hpos d hnn hnz; have := titsForm_nonpos_of_mem_positiveImaginaryRoots hd; omega

end WeylGroup
end RootTheory

/-! ### 2. Gabriel Correspondence for Positive Definite Quivers -/

section Gabriel
variable {Q : Type v} [_root_.Quiver.{w} Q] [DecidableEq Q] [Fintype Q]
  [∀ a b : Q, Fintype (a ⟶ b)]

/-- Every reflection word `TauCeti.vertexReflectionList` belongs to
`Quiver.quiverWeylGroup Q hloop`. -/
theorem vertexReflectionList_mem_quiverWeylGroup (hloop : ∀ i : Q, IsEmpty (i ⟶ i)) :
    ∀ l : List Q,
      vertexReflectionList (l := l) Q (fun i _ ↦ hloop i) ∈ quiverWeylGroup Q hloop
  | [] => by
    rw [show vertexReflectionList (l := []) Q (fun i _ ↦ hloop i) = 1 from
      LinearEquiv.ext fun d ↦ by rw [coe_vertexReflectionList, vertexPreReflectionList_nil]; rfl]
    exact one_mem _
  | i :: l => by
    rw [show vertexReflectionList (l := i :: l) Q (fun v _ ↦ hloop v) =
      vertexReflectionList (l := l) Q (fun v _ ↦ hloop v) *
        vertexReflection Q (h := hloop i) from
      LinearEquiv.ext fun d ↦ by simp only [coe_vertexReflectionList, mul_apply_eq_comp,
        coe_vertexReflection, vertexPreReflectionList_apply_cons]]
    exact mul_mem (vertexReflectionList_mem_quiverWeylGroup hloop l)
      (vertexReflection_mem_quiverWeylGroup (Q := Q) hloop i)

/-- When `titsForm Q` is positive definite, `positiveRealRoots` coincides with
`{d : Q → ℤ | (∀ i, 0 ≤ d i) ∧ titsForm Q d = 1}`. -/
theorem positiveRealRoots_eq_of_titsForm_posDef (hpd : (titsForm Q).PosDef) :
    positiveRealRoots Q (isAcyclic_of_titsForm_posDef hpd).isEmpty_hom_self =
      {d : Q → ℤ | (∀ i, 0 ≤ d i) ∧ titsForm Q d = 1} := by
  ext d
  refine ⟨fun hd ↦ ⟨hd.1, titsForm_eq_one_of_mem_positiveRealRoots hd⟩, fun ⟨hnn, h1⟩ ↦ ?_⟩
  obtain ⟨l, j, hld⟩ := (titsForm_eq_one_iff_exists_vertexPreReflectionList_single Q hpd hnn).mp h1
  exact ⟨hnn, vertexReflectionList (l := l) Q
      (fun i _ ↦ (isAcyclic_of_titsForm_posDef hpd).isEmpty_hom_self i),
    vertexReflectionList_mem_quiverWeylGroup _ l, j, by rw [coe_vertexReflectionList]; exact hld⟩

/-- **Gabriel's bijection onto positive real roots:** isomorphism classes of finite-dimensional
indecomposables biject with `Quiver.positiveRealRoots` when `titsForm Q` is positive definite. -/
noncomputable def gabrielEquivPositiveRealRoots (k : Type u) [Field k] (hpd : (titsForm Q).PosDef) :
    Skeleton (ObjectProperty.FullSubcategory
      (fun M : QuiverRep.{u, v, w, max u v w x} k Q ↦ IsFinDim k Q M ∧ Indecomposable M)) ≃
      positiveRealRoots Q (isAcyclic_of_titsForm_posDef hpd).isEmpty_hom_self :=
  (gabrielIndecomposableEquivPositiveRoot.{u, v, w, x} (k := k) hpd).trans
    (Equiv.subtypeEquivRight fun d ↦ by
      rw [positiveRealRoots_eq_of_titsForm_posDef hpd]; simp [Pi.le_def])

/-- Evaluating `gabrielEquivPositiveRealRoots` returns the integer dimension vector of a class. -/
@[simp] theorem coe_gabrielEquivPositiveRealRoots_apply (k : Type u) [Field k]
    (hpd : (titsForm Q).PosDef)
    (X : Skeleton (ObjectProperty.FullSubcategory
      (fun M : QuiverRep.{u, v, w, max u v w x} k Q ↦ IsFinDim k Q M ∧ Indecomposable M))) :
    (gabrielEquivPositiveRealRoots.{u, v, w, x} k hpd X : Q → ℤ) =
      isoClassDimVector.{u, v, w, max u x} X :=
  coe_gabrielIndecomposableEquivPositiveRoot_apply hpd X

/-- The inverse of `gabrielEquivPositiveRealRoots` sends a positive real root `d` to an
isomorphism class of dimension vector `d`. -/
@[simp] theorem isoClassDimVector_gabrielEquivPositiveRealRoots_symm_apply (k : Type u) [Field k]
    (hpd : (titsForm Q).PosDef)
    (d : positiveRealRoots Q (isAcyclic_of_titsForm_posDef hpd).isEmpty_hom_self) :
    isoClassDimVector.{u, v, w, max u x}
        ((gabrielEquivPositiveRealRoots.{u, v, w, x} k hpd).symm d) =
      (d : Q → ℤ) :=
  isoClassDimVector_gabrielIndecomposableEquivPositiveRoot_symm_apply hpd _

/-- `d ∈ positiveRealRoots` iff there exists a finite-dimensional indecomposable representation
of dimension vector `d` (under positive definite `titsForm Q`). -/
theorem dimVector_mem_positiveRealRoots_iff_exists_indecomposable (k : Type u)
    [Field k] (hpd : (titsForm Q).PosDef) (d : Q → ℤ) :
    d ∈ positiveRealRoots Q (isAcyclic_of_titsForm_posDef hpd).isEmpty_hom_self ↔
      ∃ M : QuiverRep.{u, v, w, max u v w x} k Q,
        Indecomposable M ∧ IsFinDim.{u, v, w, max u v w x} k Q M ∧
          (fun t : Q ↦ (dimVector M t : ℤ)) = d := by
  rw [positiveRealRoots_eq_of_titsForm_posDef hpd]
  simpa [Pi.le_def] using
    (nonneg_and_titsForm_eq_one_iff_exists_indecomposable.{u, v, w, x}
      (k := k) (Q := Q) hpd (d := d))

omit [DecidableEq Q] in
/-- Under positive definite `titsForm Q`, two finite-dimensional indecomposables are isomorphic iff
their dimension vectors agree. -/
theorem nonempty_iso_iff_dimVector_eq_of_posDef {k : Type u} [Field k]
    (hpd : (titsForm Q).PosDef) (M N : QuiverRep.{u, v, w, max v w x} k Q)
    (hM : Indecomposable M) (hN : Indecomposable N)
    (hfdM : IsFinDim.{u, v, w, max v w x} k Q M) (hfdN : IsFinDim.{u, v, w, max v w x} k Q N) :
    Nonempty (M ≅ N) ↔ dimVector M = dimVector N :=
  nonempty_iso_iff_dimVector_eq_of_indecomposable hpd M N hM hN hfdM hfdN

end Gabriel

/-! ### 3. Kronecker Quiver Concrete Witness -/

section KroneckerWitness

/-- The minimal imaginary root `δ = (1, 1)` on the 2-Kronecker quiver `1 ⇉ 2`. -/
@[expose] def kroneckerMinimalImaginaryRoot : TauCeti.Quiver.Kronecker (Fin 2) → ℤ := fun _ ↦ 1

/-- The Tits form vanishes on `kroneckerMinimalImaginaryRoot`. -/
theorem titsForm_kroneckerMinimalImaginaryRoot :
    titsForm (TauCeti.Quiver.Kronecker (Fin 2)) kroneckerMinimalImaginaryRoot = 0 := by
  rw [TauCeti.Quiver.Kronecker.titsForm_eq_sq (h := Fintype.card_fin 2)]
  simp [kroneckerMinimalImaginaryRoot]

/-- `kroneckerMinimalImaginaryRoot = (1, 1)` belongs to the fundamental set of `1 ⇉ 2`. -/
theorem kroneckerMinimalImaginaryRoot_mem_fundamentalSet :
    kroneckerMinimalImaginaryRoot ∈ fundamentalSet (TauCeti.Quiver.Kronecker (Fin 2)) := by
  refine ⟨fun h ↦ by simpa [kroneckerMinimalImaginaryRoot] using congrFun h .src,
    fun _ ↦ by simp [kroneckerMinimalImaginaryRoot], ?_, fun i ↦ ?_⟩
  · rw [hasConnectedSupport_def]
    have : Nonempty (dimVecSupport _ kroneckerMinimalImaginaryRoot) :=
      ⟨⟨.src, by simp [dimVecSupport, kroneckerMinimalImaginaryRoot]⟩⟩
    have hreach : ((TauCeti.Quiver.underlyingGraph _).induce
        (dimVecSupport _ kroneckerMinimalImaginaryRoot)).Adj
        ⟨.src, by simp [dimVecSupport, kroneckerMinimalImaginaryRoot]⟩
        ⟨.tgt, by simp [dimVecSupport, kroneckerMinimalImaginaryRoot]⟩ :=
      TauCeti.Quiver.underlyingGraph_adj_of_hom (TauCeti.Quiver.Kronecker.arrow (0 : Fin 2))
        TauCeti.Quiver.Kronecker.src_ne_tgt
    refine ⟨fun ⟨u, _⟩ ⟨v, _⟩ ↦ ?_⟩
    cases u <;> cases v <;>
      first | exact SimpleGraph.Reachable.rfl | exact hreach.reachable | exact hreach.symm.reachable
  · rw [titsPolarForm_single_right, TauCeti.Quiver.Kronecker.sum_univ]
    cases i <;> simp [kroneckerMinimalImaginaryRoot, Fintype.card_eq_zero, Fintype.card_fin]

/-- `kroneckerMinimalImaginaryRoot = (1, 1)` is an isotropic imaginary root of `1 ⇉ 2`. -/
theorem kroneckerMinimalImaginaryRoot_mem_isotropicRoots :
    kroneckerMinimalImaginaryRoot ∈ isotropicRoots (TauCeti.Quiver.Kronecker (Fin 2))
      (fun | .src => inferInstance | .tgt => inferInstance) :=
  ⟨⟨1, one_mem _, kroneckerMinimalImaginaryRoot,
    kroneckerMinimalImaginaryRoot_mem_fundamentalSet, rfl⟩,
    titsForm_kroneckerMinimalImaginaryRoot⟩

/-- The `k`-indexed family `M_λ = (k ⇉ k)` with arrow matrices `(1, λ)` over `1 ⇉ 2`. -/
@[expose] def kroneckerFamilyRep (k : Type u) [Field k] (c : k) :
    QuiverRep.{u, 0, 0, u} k (TauCeti.Quiver.Kronecker (Fin 2)) :=
  kroneckerOneOneRep k (fun i : Fin 2 ↦ if i = 0 then 1 else c)

private noncomputable def kroneckerLineIsoFamily (k : Type u) [Field k] (c : k) :
    kroneckerLineRep k (1 : Fin 2) c ≅ kroneckerFamilyRep k c :=
  (kroneckerLineRepIsoOneOne (1 : Fin 2) c).trans (eqToIso (by
    dsimp [kroneckerFamilyRep]; congr 1; ext i; fin_cases i <;> simp))

/-- Each `kroneckerFamilyRep k c` is finite-dimensional. -/
theorem isFinDim_kroneckerFamilyRep (k : Type u) [Field k] (c : k) :
    IsFinDim k (TauCeti.Quiver.Kronecker (Fin 2)) (kroneckerFamilyRep k c) :=
  isFinDim_kroneckerLineRep.of_iso (kroneckerLineIsoFamily k c)

/-- Each `kroneckerFamilyRep k c` has dimension vector `(1, 1) = kroneckerMinimalImaginaryRoot`. -/
theorem dimVector_kroneckerFamilyRep (k : Type u) [Field k] (c : k) :
    (fun v ↦ (dimVector (kroneckerFamilyRep k c) v : ℤ)) = kroneckerMinimalImaginaryRoot := by
  ext v; simp only [kroneckerFamilyRep, TauCeti.dimVector_kroneckerOneOneRep,
    kroneckerMinimalImaginaryRoot]; rfl

/-- Each `kroneckerFamilyRep k c` is a brick (`End M_λ` is a division ring). -/
theorem isBrick_kroneckerFamilyRep (k : Type u) [Field k] (c : k) :
    QuiverRep.IsBrick (kroneckerFamilyRep k c) :=
  ((isKingStable_kroneckerPosWeight_kroneckerLineRep (1 : Fin 2) c).isBrick
    isFinDim_kroneckerLineRep).of_iso (kroneckerLineIsoFamily k c)

/-- Each `kroneckerFamilyRep k c` is indecomposable. -/
theorem indecomposable_kroneckerFamilyRep (k : Type u) [Field k] (c : k) :
    Indecomposable (kroneckerFamilyRep k c) :=
  (isBrick_kroneckerFamilyRep k c).indecomposable

/-- Pairwise non-isomorphism: `M_λ ≅ M_μ` if and only if `λ = μ`. -/
theorem nonempty_kroneckerFamilyRep_iso_iff (k : Type u) [Field k] (c₁ c₂ : k) :
    Nonempty (kroneckerFamilyRep k c₁ ≅ kroneckerFamilyRep k c₂) ↔ c₁ = c₂ :=
  ⟨fun ⟨e⟩ ↦ nonempty_kroneckerLineRep_iso_iff.mp
      ⟨kroneckerLineIsoFamily k c₁ ≪≫ e ≪≫ (kroneckerLineIsoFamily k c₂).symm⟩,
    fun h ↦ h ▸ ⟨Iso.refl _⟩⟩

end KroneckerWitness

end Quiver
