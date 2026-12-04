module

public import PaperLib.AlgebraicGeometry.RealMatrix.Orthogonal

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Pell

/-!
# Unconditional General Signature Arithmetic Orthogonal Lattices

This module establishes the unconditional existence of finitely generated arithmetic orthogonal
lattices for every positive-weighted diagonal indefinite quadratic form
`Q_{μ,ν}(z) = ∑ i, μ i * z_i^2 - ∑ j, ν j * z_{p + j}^2` with `1 ≤ p`, `1 ≤ q`, and `3 ≤ p + q`.

For every positive integer triple `(a, c, b)`, we construct a `2`-generator integer subgroup of
`SO(diag(a, c, -b))(ℤ)` whose real Zariski closure is conjugate via diagonal scaling to the
Zariski closure of `σ(SL_2(ℝ)) ≤ SO(2, 1)(ℝ)`, using integer Eichler–Siegel unipotents when
`a * b` or `c * b` is a square and two integer Pell hyperbolic boosts otherwise. Combining these
subgroups over all signature-`(2, 1)` and `(1, 2)` coordinate triples in `Fin (p + q)` yields a
finitely generated nontrivial lattice `Γ ≤ SO(Q_{μ,ν})(ℤ)`.

## Main declarations

* `RealMatrix.isClosed_of_isMatrixZariskiClosed`: Zariski-closed matrix sets are Euclidean closed.
* `RealMatrix.isZariskiConnected_zariskiClosureGL_iSup`: Zariski connectedness is preserved under
  Zariski closures of nonempty subgroup joins.
* `RealMatrix.hasNoCompactFactors_zariskiClosureGL_iSup`: absence of compact factors is preserved
  under Zariski closures of subgroup joins.
* `RealMatrix.hasArithmeticOrthogonalLattice`: unconditional arithmetic orthogonal lattice for all
  `1 ≤ p`, `1 ≤ q`, `3 ≤ p + q` and positive integer weights `μ`, `ν`.
* `RealMatrix.exists_fg_stronglyIrreducible_indefiniteQuadForm`: unconditional finitely generated
  strongly irreducible integral subgroup preserving `Q_{μ,ν}`.
-/

@[expose] public section

namespace RealMatrix

open Matrix MvPolynomial

/-! ## Euclidean Closedness, Conjugacy Closure, and Subgroup Joins -/

section ZariskiJoins

variable {N : ℕ}

/-- Every Zariski-closed subset of `Matrix (Fin N) (Fin N) ℝ` is closed in the product (Euclidean)
topology. -/
theorem isClosed_of_isMatrixZariskiClosed {S : Set (Matrix (Fin N) (Fin N) ℝ)}
    (hS : IsMatrixZariskiClosed S) : IsClosed S := by
  have heq : S = ⋂ p : matrixVanishingIdeal S,
      {A : Matrix (Fin N) (Fin N) ℝ | matrixEval A p.1 = 0} := by
    ext A; conv_lhs => rw [← hS.closure_eq, matrixZariskiClosure_eq_zeroLocus]
    simp
  rw [heq]; refine isClosed_iInter fun p ↦ isClosed_eq ?_ continuous_const
  induction p.1 using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add f g hf hg => exact Continuous.congr (hf.add hg) fun A ↦ (matrixEval_add A f g).symm
  | mul_X f ij hf =>
    have hcoord : Continuous fun A : Matrix (Fin N) (Fin N) ℝ ↦ A ij.1 ij.2 :=
      (continuous_apply ij.2).comp (continuous_apply ij.1)
    exact Continuous.congr (hf.mul hcoord) fun A ↦ by simp

/-- Conjugation in `GL (Fin N) ℝ` commutes with `zariskiClosureGL`. -/
private lemma zariskiClosureGL_conj (T : GL (Fin N) ℝ) (G : Subgroup (GL (Fin N) ℝ)) :
    zariskiClosureGL (G.map (MulAut.conj T).toMonoidHom) =
      (zariskiClosureGL G).map (MulAut.conj T).toMonoidHom := by
  have hfwd : ∀ (S : GL (Fin N) ℝ) (H : Subgroup (GL (Fin N) ℝ)),
      (zariskiClosureGL H).map (MulAut.conj S).toMonoidHom ≤
        zariskiClosureGL (H.map (MulAut.conj S).toMonoidHom) := by
    intro S H; rintro _ ⟨g, hg, rfl⟩
    let f : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ := fun A ↦
      (S : Matrix (Fin N) (Fin N) ℝ) * A * ((S⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)
    have hf : IsPolyMatrixMap f := (isPolyMatrixMap_mul_right _).comp (isPolyMatrixMap_mul_left _)
    refine matrixZariskiClosure_mono ?_
      (hf.image_matrixZariskiClosure_subset (glMatrixSet H) ⟨g, hg, rfl⟩)
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨S * u * S⁻¹, ⟨u, hu, rfl⟩, by simp [f, Matrix.mul_assoc]⟩
  refine le_antisymm ?_ (hfwd T G)
  have h1 := hfwd T⁻¹ (G.map (MulAut.conj T).toMonoidHom)
  have h2 : (G.map (MulAut.conj T).toMonoidHom).map (MulAut.conj T⁻¹).toMonoidHom = G := by
    ext u; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hEq⟩ ↦ (by simpa [mul_assoc] using hEq : v = u) ▸ hv,
      fun hu ↦ ⟨T * u * T⁻¹, ⟨u, hu, rfl⟩, by group⟩⟩
  rw [h2] at h1; intro g hg
  exact ⟨T⁻¹ * g * T, h1 ⟨g, hg, rfl⟩, by simp [MulAut.conj_apply]; group⟩

/-- The Zariski closure of any indexed join of subgroups with Zariski-connected closures is Zariski
connected. -/
theorem isZariskiConnected_zariskiClosureGL_iSup {ι : Sort*}
    (H : ι → Subgroup (GL (Fin N) ℝ))
    (hconn : ∀ i, IsZariskiConnected (glMatrixSet (zariskiClosureGL (H i)))) :
    IsZariskiConnected (glMatrixSet (zariskiClosureGL (⨆ i, H i))) := by
  let Γ := ⨆ i, H i; let Z := zariskiClosureGL Γ
  rw [isZariskiConnected_def]; refine ⟨glMatrixSet_nonempty Z, fun U V hU hV hsub hdisj ↦ ?_⟩
  have hstep : ∀ {W : Set (Matrix (Fin N) (Fin N) ℝ)}, (W = U ∨ W = V) →
      IsMatrixZariskiClosed W → (1 : Matrix (Fin N) (Fin N) ℝ) ∈ W → glMatrixSet Z ⊆ W := by
    intro W hWUV hWcl h1W
    let S : Subgroup (GL (Fin N) ℝ) :=
      { carrier := {y : GL (Fin N) ℝ | y ∈ Z ∧
          ∀ k ∈ Z, ((k : Matrix (Fin N) (Fin N) ℝ) ∈ W ↔
            ((k * y : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) ∈ W)}
        one_mem' := ⟨Z.one_mem, fun _ _ ↦ by simp⟩
        mul_mem' := fun {y₁ y₂} ⟨hy₁, h₁⟩ ⟨hy₂, h₂⟩ ↦
          ⟨Z.mul_mem hy₁ hy₂, fun k hk ↦ (h₁ k hk).trans (by
            simpa [mul_assoc] using h₂ (k * y₁) (Z.mul_mem hk hy₁))⟩
        inv_mem' := fun {y} ⟨hy, hy_iff⟩ ↦
          ⟨Z.inv_mem hy, fun k hk ↦ by
            simpa [mul_assoc] using (hy_iff (k * y⁻¹) (Z.mul_mem hk (Z.inv_mem hy))).symm⟩ }
    have hΓS : Γ ≤ S := iSup_le fun i y hy ↦ by
      have hHiZ : zariskiClosureGL (H i) ≤ Z := zariskiClosureGL_mono (le_iSup H i)
      refine ⟨hHiZ (le_zariskiClosureGL (H i) hy), fun k hk ↦ ?_⟩
      let C := ((k : Matrix (Fin N) (Fin N) ℝ) * ·) '' glMatrixSet (zariskiClosureGL (H i))
      have hCc : IsZariskiConnected C :=
        (isPolyMatrixMap_mul_left _).isZariskiConnected_image (hconn i)
      have hCsub : C ⊆ glMatrixSet Z := by
        rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨k * h, Z.mul_mem hk (hHiZ hh), rfl⟩
      have hdisjC := hdisj.mono (Set.inter_subset_inter_left U hCsub)
        (Set.inter_subset_inter_left V hCsub)
      have hkC : (k : Matrix (Fin N) (Fin N) ℝ) ∈ C :=
        ⟨1, ⟨1, (zariskiClosureGL (H i)).one_mem, rfl⟩, mul_one _⟩
      have hkyC : ((k * y : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) ∈ C :=
        ⟨y, ⟨y, le_zariskiClosureGL (H i) hy, rfl⟩, rfl⟩
      rcases hCc.2 U V hU hV (hCsub.trans hsub) hdisjC with hCU | hCV <;> rcases hWUV with rfl | rfl
      · exact ⟨fun _ ↦ hCU hkyC, fun _ ↦ hCU hkC⟩
      · exact ⟨fun h ↦ absurd h fun hkV ↦ Set.disjoint_left.1 hdisjC ⟨hkC, hCU hkC⟩ ⟨hkC, hkV⟩,
          fun h ↦ absurd h fun hkyV ↦ Set.disjoint_left.1 hdisjC ⟨hkyC, hCU hkyC⟩ ⟨hkyC, hkyV⟩⟩
      · exact ⟨fun h ↦ absurd h fun hkU ↦ Set.disjoint_left.1 hdisjC ⟨hkC, hkU⟩ ⟨hkC, hCV hkC⟩,
          fun h ↦ absurd h fun hkyU ↦ Set.disjoint_left.1 hdisjC ⟨hkyC, hkyU⟩ ⟨hkyC, hCV hkyC⟩⟩
      · exact ⟨fun _ ↦ hCV hkyC, fun _ ↦ hCV hkC⟩
    have hΓW : glMatrixSet Γ ⊆ W := by
      rintro _ ⟨γ, hγ, rfl⟩; simpa using ((hΓS hγ).2 1 Z.one_mem).1 h1W
    rintro _ ⟨g, hg, rfl⟩; exact matrixZariskiClosure_minimal hΓW hWcl hg
  exact (hsub ⟨1, Z.one_mem, rfl⟩).imp (hstep (Or.inl rfl) hU) (hstep (Or.inr rfl) hV)

/-- If every subgroup in a family `H ι` has compact-factor-free Zariski closure, then the Zariski
closure of their join `⨆ i, H i` has no compact factors. -/
theorem hasNoCompactFactors_zariskiClosureGL_iSup {ι : Sort*}
    (H : ι → Subgroup (GL (Fin N) ℝ))
    (hncf : ∀ i, HasNoCompactFactors (zariskiClosureGL (H i))) :
    HasNoCompactFactors (zariskiClosureGL (⨆ i, H i)) := by
  let Γ := ⨆ i, H i; let Z := zariskiClosureGL Γ
  intro r ρ hρ hbdd g
  obtain ⟨U, hU, hUiff⟩ := hρ.preimage_isClosed
    (isMatrixZariskiClosed_singleton (1 : Matrix (Fin r) (Fin r) ℝ))
  have hker : Γ ≤ ρ.ker.map Z.subtype := iSup_le fun i y hy ↦ by
    have hHiZ : zariskiClosureGL (H i) ≤ Z := zariskiClosureGL_mono (le_iSup H i)
    exact ⟨⟨y, hHiZ (le_zariskiClosureGL (H i) hy)⟩,
      hncf i r (ρ.comp (Subgroup.inclusion hHiZ)) (hρ.restrict hHiZ)
        (hbdd.subset fun _ ⟨x, hx⟩ ↦ ⟨⟨x.1, hHiZ x.2⟩, hx⟩) ⟨y, le_zariskiClosureGL (H i) hy⟩,
      rfl⟩
  have hΓU : glMatrixSet Γ ⊆ U := by
    rintro _ ⟨γ, hγ, rfl⟩; rw [← hUiff ⟨γ, le_zariskiClosureGL Γ hγ⟩]
    obtain ⟨z, hz, hzEq⟩ := hker hγ
    have hz1 : ρ ⟨γ, le_zariskiClosureGL Γ hγ⟩ = 1 :=
      (Subtype.ext hzEq : z = ⟨γ, le_zariskiClosureGL Γ hγ⟩) ▸ hz
    simp [hz1]
  exact Units.ext ((hUiff g).2 (matrixZariskiClosure_minimal hΓU hU g.2))

end ZariskiJoins

/-! ## General `SL_2(ℝ)` Zariski-Density Lemmas and Spin Representation -/

section SLTwoDensity

private lemma det_eq_one_of_mem_slTwo {g : GL (Fin 2) ℝ} (hg : g ∈ slTwoSubgroup) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  obtain ⟨s, hs⟩ := hg; rw [show (g : Matrix (Fin 2) (Fin 2) ℝ) = s.1 by rw [← hs]; rfl]; exact s.2

private def transvGL (upper : Bool) (t : ℝ) : GL (Fin 2) ℝ :=
  let pos : Fin 2 × Fin 2 := if upper then (0, 1) else (1, 0)
  { val := Matrix.of fun i j ↦ if (i, j) = pos then t else if i = j then 1 else 0
    inv := Matrix.of fun i j ↦ if (i, j) = pos then -t else if i = j then 1 else 0
    val_inv := by
      cases upper <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pos, Matrix.mul_apply])
    inv_val := by
      cases upper <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pos, Matrix.mul_apply]) }

private lemma transvGL_mem_slTwo (upper : Bool) (t : ℝ) : transvGL upper t ∈ slTwoSubgroup :=
  ⟨⟨(transvGL upper t : Matrix (Fin 2) (Fin 2) ℝ), by
    cases upper <;> simp [transvGL, Matrix.det_fin_two]⟩, Units.ext rfl⟩

private lemma slTwoSubgroup_le_of_transv {H : Subgroup (GL (Fin 2) ℝ)}
    (hT : ∀ (u : Bool) (t : ℝ), transvGL u t ∈ H) : slTwoSubgroup ≤ H := by
  intro g hg; have hdetg := det_eq_one_of_mem_slTwo hg
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdetg
  have hnz : ∀ h : GL (Fin 2) ℝ, (h : Matrix (Fin 2) (Fin 2) ℝ).det = 1 → h 0 0 ≠ 0 →
      h ∈ H := fun h hdh ha ↦ by
    have hdh' : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdh
    have heq : h = transvGL false (h 1 0 / h 0 0) * ((transvGL true (h 0 0) *
        transvGL false (-(h 0 0)⁻¹) * transvGL true (h 0 0)) * (transvGL true (-1) *
        transvGL false 1 * transvGL true (-1))) * transvGL true (h 0 1 / h 0 0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [transvGL, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [ha]; left; ring
      · field_simp [ha]; ring
      · field_simp [ha]; ring
      · field_simp [ha]; linear_combination hdh'
    rw [heq]
    exact H.mul_mem (H.mul_mem (hT _ _) (H.mul_mem (H.mul_mem (H.mul_mem (hT _ _) (hT _ _))
      (hT _ _)) (H.mul_mem (H.mul_mem (hT _ _) (hT _ _)) (hT _ _)))) (hT _ _)
  by_cases ha : g 0 0 = 0
  · have hc : g 1 0 ≠ 0 := fun h ↦ by
      rw [ha, h, zero_mul, mul_zero, sub_self] at hdet; norm_num at hdet
    have hdet' : ((transvGL true 1 * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, hdetg, mul_one]
      simp [transvGL, Matrix.det_fin_two]
    have hprod := hnz (transvGL true 1 * g) hdet' (by
      simpa [transvGL, Matrix.mul_apply, Fin.sum_univ_two, ha] using hc)
    have hinv : transvGL true (-1) * transvGL true 1 = 1 := Units.ext (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [transvGL, Matrix.mul_apply])
    simpa [← mul_assoc, hinv] using H.mul_mem (hT true (-1)) hprod
  · exact hnz g hdetg ha

private lemma poly_eq_zero_of_eval_inj {f : ℕ → ℝ} (hf : Function.Injective f) {P : Polynomial ℝ}
    (hP : ∀ n : ℕ, P.eval (f n) = 0) : P = 0 := by
  by_contra hP0
  have hfin : (Set.range f).Finite := P.roots.toFinset.finite_toSet.subset fun _ ⟨n, hn⟩ ↦ hn ▸ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
    exact hP n
  exact Set.infinite_range_of_injective hf hfin

/-- For any nonzero `s₀ : ℝ`, `⟨U_+(s₀), U_-(s₀)⟩` is Zariski dense in `SL(2, ℝ)`. -/
private lemma slTwoSubgroup_le_zariskiClosure_transvections {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    slTwoSubgroup ≤ zariskiClosureGL
      (Subgroup.closure ({transvGL true s₀, transvGL false s₀} : Set (GL (Fin 2) ℝ))) := by
  let Δ := Subgroup.closure ({transvGL true s₀, transvGL false s₀} : Set (GL (Fin 2) ℝ))
  have hinj : Function.Injective fun n : ℕ ↦ s₀ * (n : ℝ) := fun m n hmn ↦
    Nat.cast_injective (mul_left_cancel₀ hs₀ hmn)
  refine slTwoSubgroup_le_of_transv fun u t ↦ ?_
  have hpow : ∀ n : ℕ, transvGL u (s₀ * (n : ℝ)) ∈ Δ := fun n ↦ by
    have hp : (transvGL u s₀) ^ n = transvGL u (s₀ * (n : ℝ)) := by
      induction n with
      | zero =>
        cases u <;> (apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [transvGL])
      | succ n ih =>
        rw [pow_succ, ih]; cases u <;> (apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [transvGL, Matrix.mul_apply, Fin.sum_univ_two])
        all_goals ring
    rw [← hp]; refine Δ.pow_mem (Subgroup.subset_closure ?_) n; cases u <;> simp
  let pos : Fin 2 × Fin 2 := if u then (0, 1) else (1, 0)
  let toP : MvPolynomial (Fin 2 × Fin 2) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C fun kl : Fin 2 × Fin 2 ↦
      if kl = pos then Polynomial.X else if kl.1 = kl.2 then 1 else 0
  have hev : ∀ p s, matrixEval (transvGL u s : Matrix (Fin 2) (Fin 2) ℝ) p = (toP p).eval s := by
    intro p s; induction p using MvPolynomial.induction_on with
    | C _ => simp [toP]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | mul_X _ kl h₁ =>
      rw [matrixEval_mul, map_mul, Polynomial.eval_mul, h₁]
      simp only [matrixEval_X, transvGL, pos, toP, MvPolynomial.eval₂Hom_X', Matrix.of_apply]
      split_ifs <;> simp
  rw [mem_zariskiClosureGL_iff, mem_matrixZariskiClosure_iff]; intro p hp
  rw [hev p t, poly_eq_zero_of_eval_inj hinj fun n ↦
    (hev p _).symm.trans (hp _ ⟨transvGL u (s₀ * n), hpow n, rfl⟩)]
  simp

private noncomputable def diagGL {N : ℕ} (d : Fin N → ℝ) (hd : ∀ i, d i ≠ 0) : GL (Fin N) ℝ :=
  { val := Matrix.diagonal d
    inv := Matrix.diagonal fun i ↦ (d i)⁻¹
    val_inv := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs with h <;> simp [hd]
    inv_val := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs with h <;> simp [hd] }

private noncomputable def diagTwoGL {r : ℝ} (hr : r ≠ 0) : GL (Fin 2) ℝ :=
  diagGL ![r, r⁻¹] fun i ↦ by fin_cases i <;> simp [hr]

private lemma diagTwoGL_mem_slTwo {r : ℝ} (hr : r ≠ 0) : diagTwoGL hr ∈ slTwoSubgroup :=
  ⟨⟨(diagTwoGL hr : Matrix (Fin 2) (Fin 2) ℝ), by simp [diagTwoGL, diagGL, hr]⟩, Units.ext rfl⟩

private noncomputable def boostTwoGL {r : ℝ} (hr : r ≠ 0) : GL (Fin 2) ℝ :=
  let c := (r + r⁻¹) / 2; let s := (r - r⁻¹) / 2
  { val := Matrix.of fun i j ↦ if i = j then c else s
    inv := Matrix.of fun i j ↦ if i = j then c else -s
    val_inv := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [c, s, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hr] <;> ring
    inv_val := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [c, s, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hr] <;> ring }

private lemma boostTwoGL_mem_slTwo {r : ℝ} (hr : r ≠ 0) : boostTwoGL hr ∈ slTwoSubgroup :=
  ⟨⟨(boostTwoGL hr : Matrix (Fin 2) (Fin 2) ℝ), by
    simp only [boostTwoGL, Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, Fin.isValue,
      Fin.reduceEq]
    field_simp [hr]; ring⟩, Units.ext rfl⟩

private lemma diagTwoGL_pow {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    (diagTwoGL hr) ^ n = diagTwoGL (pow_ne_zero n hr) := by
  induction n with
  | zero => apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagTwoGL, diagGL]
  | succ n ih =>
    rw [pow_succ, ih]; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagTwoGL, diagGL, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]; ring

private lemma boostTwoGL_pow {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    (boostTwoGL hr) ^ n = boostTwoGL (pow_ne_zero n hr) := by
  induction n with
  | zero => apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [boostTwoGL]
  | succ n ih =>
    rw [pow_succ, ih]; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boostTwoGL, Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;>
      field_simp [hr, pow_ne_zero n hr] <;> ring

private lemma laurent_curve_eval_eq_zero {A : ∀ {t : ℝ}, t ≠ 0 → Matrix (Fin 2) (Fin 2) ℝ}
    {B : Fin 2 → Fin 2 → Polynomial ℝ}
    (hAB : ∀ {t : ℝ} (ht : t ≠ 0) (i j : Fin 2), A ht i j = (B i j).eval t / t)
    {r₀ : ℝ} (hr₀ : 1 < r₀) {p : MvPolynomial (Fin 2 × Fin 2) ℝ}
    (hp : ∀ n : ℕ, matrixEval (A (pow_ne_zero n (by linarith : r₀ ≠ 0))) p = 0)
    {t : ℝ} (ht : t ≠ 0) : matrixEval (A ht) p = 0 := by
  have hex : ∀ q : MvPolynomial (Fin 2 × Fin 2) ℝ,
      ∃ (d : ℕ) (Q : Polynomial ℝ), ∀ {s : ℝ} (hs : s ≠ 0),
        s ^ d * matrixEval (A hs) q = Q.eval s := by
    intro q; induction q using MvPolynomial.induction_on with
    | C a => exact ⟨0, Polynomial.C a, fun _ ↦ by simp⟩
    | add q₁ q₂ h₁ h₂ =>
      obtain ⟨d₁, Q₁, hQ₁⟩ := h₁; obtain ⟨d₂, Q₂, hQ₂⟩ := h₂
      refine ⟨d₁ + d₂, Polynomial.X ^ d₂ * Q₁ + Polynomial.X ^ d₁ * Q₂, fun hs ↦ ?_⟩
      simp only [matrixEval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, ← hQ₁ hs, ← hQ₂ hs, pow_add]; ring
    | mul_X q kl hq =>
      obtain ⟨d, Q, hQ⟩ := hq; refine ⟨d + 1, Q * B kl.1 kl.2, fun hs ↦ ?_⟩
      simp only [matrixEval_mul, matrixEval_X, hAB hs, Polynomial.eval_mul, ← hQ hs, pow_succ]
      field_simp [hs]
  obtain ⟨d, Q, hQ⟩ := hex p
  have hQ0 : Q = 0 := poly_eq_zero_of_eval_inj (pow_right_strictMono₀ hr₀).injective fun n ↦ by
    rw [← hQ (pow_ne_zero n (by linarith)), hp n, mul_zero]
  have hmul : t ^ d * matrixEval (A ht) p = 0 := by rw [hQ ht, hQ0, Polynomial.eval_zero]
  exact (mul_eq_zero.1 hmul).resolve_left (pow_ne_zero d ht)

/-- Two nontrivial hyperbolic elements `diag(r₁, r₁⁻¹)` and `boost(r₂)` with `1 < r₁` and `1 < r₂`
generate a Zariski-dense subgroup of `SL(2, ℝ)`. -/
private lemma slTwoSubgroup_le_zariskiClosure_diag_boost {r₁ r₂ : ℝ} (hr₁ : 1 < r₁) (hr₂ : 1 < r₂) :
    slTwoSubgroup ≤ zariskiClosureGL
      (Subgroup.closure ({diagTwoGL (by linarith : r₁ ≠ 0),
        boostTwoGL (by linarith : r₂ ≠ 0)} : Set (GL (Fin 2) ℝ))) := by
  have hr₁0 : r₁ ≠ 0 := by linarith
  have hr₂0 : r₂ ≠ 0 := by linarith
  let Δ := Subgroup.closure ({diagTwoGL hr₁0, boostTwoGL hr₂0} : Set (GL (Fin 2) ℝ))
  let Z := zariskiClosureGL Δ
  have hdiag_all : ∀ {t : ℝ} (ht : t ≠ 0), diagTwoGL ht ∈ Z := fun {t} ht ↦ by
    rw [mem_zariskiClosureGL_iff, mem_matrixZariskiClosure_iff]; intro p hp
    let B : Fin 2 → Fin 2 → Polynomial ℝ := fun i j ↦
      if i = 0 ∧ j = 0 then Polynomial.X ^ 2 else if i = 1 ∧ j = 1 then 1 else 0
    refine laurent_curve_eval_eq_zero (A := fun {s} hs ↦ (diagTwoGL hs : Matrix (Fin 2) (Fin 2) ℝ))
      (B := B) (fun {s} hs i j ↦ ?_) hr₁ (fun n ↦ hp _ ⟨_, diagTwoGL_pow hr₁0 n ▸
        Δ.pow_mem (Subgroup.subset_closure (by simp)) n, rfl⟩) ht
    fin_cases i <;> fin_cases j <;> simp [diagTwoGL, diagGL, B]; field_simp [hs]
  have hboost_all : ∀ {t : ℝ} (ht : t ≠ 0), boostTwoGL ht ∈ Z := fun {t} ht ↦ by
    rw [mem_zariskiClosureGL_iff, mem_matrixZariskiClosure_iff]; intro p hp
    let B : Fin 2 → Fin 2 → Polynomial ℝ := fun i j ↦
      if i = j then Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 + 1)
      else Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 - 1)
    refine laurent_curve_eval_eq_zero (A := fun {s} hs ↦ (boostTwoGL hs : Matrix (Fin 2) (Fin 2) ℝ))
      (B := B) (fun {s} hs i j ↦ ?_) hr₂ (fun n ↦ hp _ ⟨_, boostTwoGL_pow hr₂0 n ▸
        Δ.pow_mem (Subgroup.subset_closure (by simp)) n, rfl⟩) ht
    fin_cases i <;> fin_cases j <;> simp [boostTwoGL, B] <;> field_simp [hs]
  have hclosed := isClosed_of_isMatrixZariskiClosed (isMatrixZariskiClosed_matrixZariskiClosure
    (glMatrixSet Δ))
  have hconj_mem : ∀ (u : ℝ) (hu : 0 < u) (s : ℝ),
      (Matrix.of fun i j : Fin 2 ↦
        if i = j then Real.sqrt (1 + s ^ 2)
        else if i = 0 ∧ j = 1 then u ^ 2 * s else u⁻¹ ^ 2 * s) ∈
        matrixZariskiClosure (glMatrixSet Δ) := fun u hu s ↦ by
    let τ : ℝ := Real.sqrt (1 + s ^ 2) + s
    have hτpos : 0 < τ := by
      have habs : |s| < Real.sqrt (1 + s ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
      linarith [neg_le_abs s]
    have hτinv : τ⁻¹ = Real.sqrt (1 + s ^ 2) - s := inv_eq_of_mul_eq_one_right (by
      have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
      dsimp only [τ]; nlinarith)
    have hmem : diagTwoGL hu.ne' * boostTwoGL hτpos.ne' * (diagTwoGL hu.ne')⁻¹ ∈ Z :=
      Z.mul_mem (Z.mul_mem (hdiag_all hu.ne') (hboost_all hτpos.ne')) (Z.inv_mem (hdiag_all hu.ne'))
    have heq : ((diagTwoGL hu.ne' * boostTwoGL hτpos.ne' * (diagTwoGL hu.ne')⁻¹ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of fun i j : Fin 2 ↦
          if i = j then Real.sqrt (1 + s ^ 2)
          else if i = 0 ∧ j = 1 then u ^ 2 * s else u⁻¹ ^ 2 * s := by
      have hc : (τ + τ⁻¹) / 2 = Real.sqrt (1 + s ^ 2) := by rw [hτinv]; dsimp only [τ]; ring
      have hs' : (τ - τ⁻¹) / 2 = s := by rw [hτinv]; dsimp only [τ]; ring
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagTwoGL, diagGL, boostTwoGL, Matrix.mul_apply, Fin.sum_univ_two, hc, hs'] <;>
        field_simp [hu.ne']
    exact heq ▸ hmem
  have htend_inv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 4)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hsqrt_tend : ∀ x : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (1 + (x / ((n : ℝ) + 1) ^ 2) ^ 2)) Filter.atTop (nhds 1) := fun x ↦ by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (x / ((n : ℝ) + 1) ^ 2) ^ 2) Filter.atTop (nhds 0) := by
      rw [show (fun n : ℕ ↦ (x / ((n : ℝ) + 1) ^ 2) ^ 2) = fun n : ℕ ↦ x ^ 2 * ((n + 1 : ℝ) ^ 4)⁻¹
        by ext n; rw [div_pow, div_eq_mul_inv, ← pow_mul]]
      simpa using htend_inv.const_mul (x ^ 2)
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto 1).comp (by simpa using h0.const_add 1)
  have hdiv_tend : ∀ x : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1) ^ 4) Filter.atTop (nhds 0) := fun x ↦ by
    simpa [show (fun n : ℕ ↦ x / ((n : ℝ) + 1) ^ 4) = fun n : ℕ ↦ x * ((n + 1 : ℝ) ^ 4)⁻¹ by
      ext n; ring] using htend_inv.const_mul x
  refine slTwoSubgroup_le_of_transv fun upper x ↦ ?_
  rw [mem_zariskiClosureGL_iff]
  let u : ℕ → ℝ := fun n ↦ if upper then (n : ℝ) + 1 else ((n : ℝ) + 1)⁻¹
  let seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ Matrix.of fun i j : Fin 2 ↦
    if i = j then Real.sqrt (1 + (x / ((n : ℝ) + 1) ^ 2) ^ 2)
    else if i = 0 ∧ j = 1 then u n ^ 2 * (x / ((n : ℝ) + 1) ^ 2)
    else (u n)⁻¹ ^ 2 * (x / ((n : ℝ) + 1) ^ 2)
  have hpos : ∀ n : ℕ, (n : ℝ) + 1 ≠ 0 := fun n ↦ by positivity
  have hlim : Filter.Tendsto seq Filter.atTop
      (nhds (transvGL upper x : Matrix (Fin 2) (Fin 2) ℝ)) :=
    tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * (x / ((n : ℝ) + 1) ^ 2))
          Filter.atTop (nhds x) := tendsto_const_nhds.congr fun n ↦ by field_simp [hpos n]
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2 * (x / ((n : ℝ) + 1) ^ 2))
          Filter.atTop (nhds 0) := (hdiv_tend x).congr fun n ↦ by field_simp [hpos n]
      cases upper <;> fin_cases i <;> fin_cases j <;>
        (first
        | simpa [seq, u, transvGL] using hsqrt_tend x
        | simpa [seq, u, transvGL] using h1
        | simpa [seq, u, transvGL] using h0)
  exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦
    hconj_mem (u n) (by cases upper <;> dsimp only [u] <;> positivity) (x / ((n : ℝ) + 1) ^ 2))

private noncomputable def spinMat' (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2
    else if i = 0 ∧ j = 1 then a * b - c * d
    else if i = 0 ∧ j = 2 then (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2
    else if i = 1 ∧ j = 0 then a * c - b * d
    else if i = 1 ∧ j = 1 then a * d + b * c
    else if i = 1 ∧ j = 2 then a * c + b * d
    else if i = 2 ∧ j = 0 then (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2
    else if i = 2 ∧ j = 1 then a * b + c * d
    else (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2

private lemma spinMat'_one : spinMat' (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinMat']

private lemma spinMat'_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    spinMat' (A * B) = spinMat' A * spinMat' B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinMat', Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

private noncomputable def spinHom' : slTwoSubgroup →* GL (Fin (2 + 1)) ℝ where
  toFun g :=
    { val := spinMat' (g.1 : Matrix (Fin 2) (Fin 2) ℝ)
      inv := spinMat' ((g.1⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      val_inv := by
        rw [← spinMat'_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, spinMat'_one]
      inv_val := by
        rw [← spinMat'_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, spinMat'_one] }
  map_one' := Units.ext spinMat'_one
  map_mul' a b := Units.ext (spinMat'_mul a.1 b.1)

private lemma isPolyGroupHom_spinHom' : IsPolyGroupHom spinHom' := by
  refine ⟨spinMat', ?_, fun _ ↦ rfl⟩
  let x00 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (0, 0)
  let x01 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (0, 1)
  let x10 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (1, 0)
  let x11 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (1, 1)
  refine ⟨fun i j ↦
    if i = 0 ∧ j = 0 then C (1 / 2 : ℝ) * (x00 ^ 2 - x01 ^ 2 - x10 ^ 2 + x11 ^ 2)
    else if i = 0 ∧ j = 1 then x00 * x01 - x10 * x11
    else if i = 0 ∧ j = 2 then C (1 / 2 : ℝ) * (x00 ^ 2 + x01 ^ 2 - x10 ^ 2 - x11 ^ 2)
    else if i = 1 ∧ j = 0 then x00 * x10 - x01 * x11
    else if i = 1 ∧ j = 1 then x00 * x11 + x01 * x10
    else if i = 1 ∧ j = 2 then x00 * x10 + x01 * x11
    else if i = 2 ∧ j = 0 then C (1 / 2 : ℝ) * (x00 ^ 2 - x01 ^ 2 + x10 ^ 2 - x11 ^ 2)
    else if i = 2 ∧ j = 1 then x00 * x01 + x10 * x11
    else C (1 / 2 : ℝ) * (x00 ^ 2 + x01 ^ 2 + x10 ^ 2 + x11 ^ 2), fun A i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [spinMat', x00, x01, x10, x11] <;> ring

private lemma spinHom'_mem_specialOrthogonalPQ (g : slTwoSubgroup) :
    spinHom' g ∈ specialOrthogonalPQ 2 1 := by
  have hd : (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using det_eq_one_of_mem_slTwo g.2
  rw [mem_specialOrthogonalPQ_iff]; refine ⟨?_, ?_⟩
  · have hw0 : signatureDiagWeights 2 1 0 = 1 := signatureDiagWeights_castAdd 2 1 0
    have hw1 : signatureDiagWeights 2 1 1 = 1 := signatureDiagWeights_castAdd 2 1 1
    have hw2 : signatureDiagWeights 2 1 2 = -1 := signatureDiagWeights_natAdd 2 1 0
    have hsq : ((g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
        (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 = 1 := by
      rw [hd]; norm_num
    rw [Matrix.mul_assoc]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinHom', spinMat', Matrix.mul_apply, Fin.sum_univ_three, hw0, hw1, hw2]
    · linear_combination hsq
    · ring
    · ring
    · ring
    · linear_combination hsq
    · ring
    · ring
    · ring
    · linear_combination -hsq
  · have hcube : ((g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
        (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 3 = 1 := by
      rw [hd]; norm_num
    change (spinMat' (g.1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1; rw [Matrix.det_fin_three]
    simp only [spinMat', Matrix.of_apply, Fin.isValue, true_and, false_and, ite_true, ite_false,
      Fin.reduceEq]
    linear_combination hcube

private lemma isIrreducibleLinearAction_spinHom'_range :
    IsIrreducibleLinearAction spinHom'.range := by
  rw [isIrreducibleLinearAction_iff]; refine ⟨by decide, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right; obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
    let e0 : Fin 3 → ℝ := Pi.single 0 1; let e1 : Fin 3 → ℝ := Pi.single 1 1
    let e2 : Fin 3 → ℝ := Pi.single 2 1
    have hact : ∀ u t, ∀ w ∈ W, spinMat' (transvGL u t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w ∈ W :=
      fun u t w hw ↦ hW _ ⟨⟨transvGL u t, transvGL_mem_slTwo u t⟩, rfl⟩ w hw
    have hdp : ∀ w ∈ W, (w 2 - w 0) • (e0 + e2) ∈ W := fun w hw ↦
      (show spinMat' (transvGL true 1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w +
          spinMat' (transvGL true (-1) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w - (2 : ℝ) • w =
          (w 2 - w 0) • (e0 + e2) by
        ext i; fin_cases i <;> simp [e0, e2, spinMat', transvGL, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;> ring) ▸
        W.sub_mem (W.add_mem (hact true 1 w hw) (hact true (-1) w hw)) (W.smul_mem 2 hw)
    have hdm : ∀ w ∈ W, (w 2 + w 0) • (e2 - e0) ∈ W := fun w hw ↦
      (show spinMat' (transvGL false 1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w +
          spinMat' (transvGL false (-1) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w - (2 : ℝ) • w =
          (w 2 + w 0) • (e2 - e0) by
        ext i; fin_cases i <;> simp [e0, e2, spinMat', transvGL, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;> ring) ▸
        W.sub_mem (W.add_mem (hact false 1 w hw) (hact false (-1) w hw)) (W.smul_mem 2 hw)
    have hfp : ∀ w ∈ W, (2 : ℝ)⁻¹ • (spinMat' (transvGL true 1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w -
          spinMat' (transvGL true (-1) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w) =
          w 1 • (e0 + e2) + (w 2 - w 0) • e1 := fun w _ ↦ by
      ext i; fin_cases i <;> simp [e0, e1, e2, spinMat', transvGL, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> ring
    have he02 : e0 + e2 ∈ W ∨ e2 - e0 ∈ W := by
      by_cases h1 : v 2 - v 0 ≠ 0
      · exact Or.inl (by simpa [h1] using W.smul_mem (v 2 - v 0)⁻¹ (hdp v hvW))
      · push Not at h1; by_cases h2 : v 2 + v 0 ≠ 0
        · exact Or.inr (by simpa [h2] using W.smul_mem (v 2 + v 0)⁻¹ (hdm v hvW))
        · push Not at h2
          have hv00 : v 0 = 0 := by linarith
          have hv20 : v 2 = 0 := by linarith
          have hv1 : v 1 ≠ 0 := fun h ↦ hv0 (funext fun i ↦ by fin_cases i <;> assumption)
          have hmem : v 1 • (e0 + e2) ∈ W := by
            have hl := hfp v hvW; rw [hv00, hv20, sub_self, zero_smul, add_zero] at hl
            exact hl ▸ W.smul_mem _ (W.sub_mem (hact true 1 v hvW) (hact true (-1) v hvW))
          exact Or.inl (by simpa [hv1] using W.smul_mem (v 1)⁻¹ hmem)
    have hboth : e0 + e2 ∈ W ∧ e2 - e0 ∈ W := by
      rcases he02 with hm | hm
      · refine ⟨hm, ?_⟩; have h := hdm (e0 + e2) hm
        rw [show (e0 + e2) 2 + (e0 + e2) 0 = 2 by simp [e0, e2]; norm_num] at h
        simpa using W.smul_mem (2 : ℝ)⁻¹ h
      · refine ⟨?_, hm⟩; have h := hdp (e2 - e0) hm
        rw [show (e2 - e0) 2 - (e2 - e0) 0 = 2 by simp [e0, e2]; norm_num] at h
        simpa using W.smul_mem (2 : ℝ)⁻¹ h
    have he1W : e1 ∈ W := by
      have hl := hfp (e2 - e0) hboth.2
      rw [show (e2 - e0) 1 = 0 by simp [e0, e2],
        show (e2 - e0) 2 - (e2 - e0) 0 = 2 by simp [e0, e2]; norm_num, zero_smul, zero_add] at hl
      have h2e : (2 : ℝ) • e1 ∈ W :=
        hl ▸ W.smul_mem _ (W.sub_mem (hact true 1 _ hboth.2) (hact true (-1) _ hboth.2))
      simpa using W.smul_mem (2 : ℝ)⁻¹ h2e
    have he2W : e2 ∈ W := by
      have h2e : (2 : ℝ) • e2 ∈ W :=
        (show (e0 + e2) + (e2 - e0) = (2 : ℝ) • e2 by ext i; fin_cases i <;> simp [e0, e2]; ring) ▸
          W.add_mem hboth.1 hboth.2
      simpa using W.smul_mem (2 : ℝ)⁻¹ h2e
    have he0W : e0 ∈ W := (show e0 = (e0 + e2) - e2 by ext i; fin_cases i <;> simp [e0, e2]) ▸
      W.sub_mem hboth.1 he2W
    rw [eq_top_iff]; intro x _
    rw [show x = x 0 • e0 + x 1 • e1 + x 2 • e2 by ext i; fin_cases i <;> simp [e0, e1, e2]]
    exact W.add_mem (W.add_mem (W.smul_mem _ he0W) (W.smul_mem _ he1W)) (W.smul_mem _ he2W)

end SLTwoDensity

/-! ## Weighted 3D Arithmetic Subgroups for Arbitrary Positive Weights `(a, c, b)` -/

section WeightedThreeDim

private def unipWeightedMat (pos : Bool) (a c m k : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  let ε : ℤ := if pos then 1 else -1
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 - 2 * k ^ 2 * m ^ 2 * a * c
    else if i = 0 ∧ j = 1 then ε * (2 * k * m * c)
    else if i = 0 ∧ j = 2 then ε * (2 * k ^ 2 * m ^ 3 * c)
    else if i = 1 ∧ j = 0 then -ε * (2 * k * m * a)
    else if i = 1 ∧ j = 1 then 1
    else if i = 1 ∧ j = 2 then 2 * k * m ^ 2
    else if i = 2 ∧ j = 0 then -ε * (2 * k ^ 2 * m * a ^ 2 * c)
    else if i = 2 ∧ j = 1 then 2 * k * a * c
    else 1 + 2 * k ^ 2 * m ^ 2 * a * c

private def unipWeightedGL (pos : Bool) (a c m : ℤ) : GL (Fin 3) ℤ :=
  { val := unipWeightedMat pos a c m 1
    inv := unipWeightedMat pos a c m (-1)
    val_inv := by
      cases pos <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [unipWeightedMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)
    inv_val := by
      cases pos <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [unipWeightedMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring) }

private def pellHypMat (idx : Fin 2) (w b u v : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  if idx = 0 then
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then u else if i = 0 ∧ j = 2 then b * v else if i = 1 ∧ j = 1 then 1
      else if i = 2 ∧ j = 0 then w * v else if i = 2 ∧ j = 2 then u else 0
  else
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then u else if i = 1 ∧ j = 2 then b * v
      else if i = 2 ∧ j = 1 then w * v else if i = 2 ∧ j = 2 then u else 0

private lemma pellHypMat_mul_neg (idx : Fin 2) (w b u v : ℤ) (h : u ^ 2 - w * b * v ^ 2 = 1) :
    pellHypMat idx w b u v * pellHypMat idx w b u (-v) = 1 := by
  have h' : u * u = 1 + w * b * (v * v) := by linear_combination h
  fin_cases idx <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [pellHypMat, Matrix.mul_apply, Fin.sum_univ_three, mul_assoc, h'] <;> ring)

private def pellHypGL (idx : Fin 2) (w b u v : ℤ) (h : u ^ 2 - w * b * v ^ 2 = 1) : GL (Fin 3) ℤ :=
  { val := pellHypMat idx w b u v
    inv := pellHypMat idx w b u (-v)
    val_inv := pellHypMat_mul_neg idx w b u v h
    inv_val := by simpa using pellHypMat_mul_neg idx w b u (-v) (by linear_combination h) }

private noncomputable def scale3GL {a c b : ℕ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) :
    GL (Fin 3) ℝ :=
  diagGL ![Real.sqrt a, Real.sqrt c, Real.sqrt b] fun k ↦ by
    fin_cases k
    · exact (Real.sqrt_pos.2 (Nat.cast_pos.2 ha)).ne'
    · exact (Real.sqrt_pos.2 (Nat.cast_pos.2 hc)).ne'
    · exact (Real.sqrt_pos.2 (Nat.cast_pos.2 hb)).ne'

private lemma conj_unipWeightedGL (pos : Bool) {a c b m : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hb : 0 < b) (hm : a * b = m * m) :
    scale3GL ha hc hb * intToRealGL (unipWeightedGL pos a c m) * (scale3GL ha hc hb)⁻¹ =
      let s₀ : ℝ := 2 * (m : ℝ) * (Real.sqrt a * Real.sqrt c)
      spinHom' ⟨transvGL pos s₀, transvGL_mem_slTwo pos s₀⟩ := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 (Nat.cast_pos.2 ha)
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 (Nat.cast_pos.2 hc)
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 (Nat.cast_pos.2 hb)
  have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt (Nat.cast_nonneg a)
  have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt (Nat.cast_nonneg c)
  have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt (Nat.cast_nonneg b)
  have hab_m : Real.sqrt a * Real.sqrt b = m := (sq_eq_sq₀ (by positivity) (by positivity)).1 (by
    rw [mul_pow, hsq_a, hsq_b, sq]; exact_mod_cast hm)
  cases pos <;> (apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [scale3GL, diagGL, unipWeightedGL, unipWeightedMat, spinHom', spinMat', transvGL,
      Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hsa.ne', hsc.ne', hsb.ne'] <;>
    rw [← hab_m] <;> rw [← hsq_a] <;> (try rw [← hsq_c]) <;>
    simp only [Real.sqrt_sq hsa.le, Real.sqrt_sq hsc.le] <;> ring)

private lemma pell_r_identities {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {u v : ℤ} (hu : 1 < u)
    (hv : 0 < v) (huv : u ^ 2 - (a : ℤ) * (b : ℤ) * v ^ 2 = 1) :
    ∃ r : ℝ, 1 < r ∧ r ^ 4 + 1 = 2 * (u : ℝ) * r ^ 2 ∧
      r ^ 4 - 1 = 2 * Real.sqrt a * Real.sqrt b * (v : ℝ) * r ^ 2 := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 (Nat.cast_pos.2 ha)
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 (Nat.cast_pos.2 hb)
  have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt (Nat.cast_nonneg a)
  have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt (Nat.cast_nonneg b)
  have huR : (1 : ℝ) < u := by exact_mod_cast hu
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have huvR : (u : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast huv
  let lam : ℝ := (u : ℝ) + Real.sqrt a * Real.sqrt b * (v : ℝ)
  have hlam : 1 < lam := by dsimp only [lam]; nlinarith [mul_pos (mul_pos hsa hsb) hvR]
  let r : ℝ := Real.sqrt lam
  have hr : 1 < r := by simpa using Real.sqrt_lt_sqrt zero_le_one hlam
  have hsq_r : r ^ 2 = (u : ℝ) + Real.sqrt a * Real.sqrt b * (v : ℝ) := Real.sq_sqrt (by linarith)
  have hprod : ((u : ℝ) + Real.sqrt a * Real.sqrt b * (v : ℝ)) *
      ((u : ℝ) - Real.sqrt a * Real.sqrt b * (v : ℝ)) = 1 := by
    rw [← hsq_a, ← hsq_b] at huvR; linear_combination huvR
  refine ⟨r, hr, ?_, ?_⟩
  · linear_combination (r ^ 2 - (u : ℝ) + Real.sqrt a * Real.sqrt b * (v : ℝ)) * hsq_r - hprod
  · linear_combination (r ^ 2 + (u : ℝ) - Real.sqrt a * Real.sqrt b * (v : ℝ)) * hsq_r + hprod

private lemma conj_pellHyp02GL {a c b : ℕ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b)
    {u v : ℤ} (hu : 1 < u) (hv : 0 < v) (huv : u ^ 2 - (a : ℤ) * (b : ℤ) * v ^ 2 = 1) :
    ∃ (r : ℝ) (hr : 1 < r),
      scale3GL ha hc hb * intToRealGL (pellHypGL 0 a b u v huv) * (scale3GL ha hc hb)⁻¹ =
        spinHom' ⟨diagTwoGL (by linarith : r ≠ 0), diagTwoGL_mem_slTwo (by linarith : r ≠ 0)⟩ := by
  obtain ⟨r, hr, hsq_r4, hsq_r4m⟩ := pell_r_identities ha hb hu hv huv
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 (Nat.cast_pos.2 ha)
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 (Nat.cast_pos.2 hc)
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 (Nat.cast_pos.2 hb)
  have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt (Nat.cast_nonneg a)
  have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt (Nat.cast_nonneg b)
  refine ⟨r, hr, Units.ext ?_⟩; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scale3GL, diagGL, pellHypGL, pellHypMat, spinHom', spinMat', diagTwoGL,
      Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hsa.ne', hsc.ne', hsb.ne', (by linarith : r ≠ 0)]
  · linear_combination -hsq_r4
  · linear_combination -Real.sqrt b * hsq_r4m - 2 * Real.sqrt a * (v : ℝ) * r ^ 2 * hsq_b
  · linear_combination -Real.sqrt a * hsq_r4m - 2 * Real.sqrt b * (v : ℝ) * r ^ 2 * hsq_a
  · linear_combination -hsq_r4

private lemma conj_pellHyp12GL {a c b : ℕ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b)
    {u v : ℤ} (hu : 1 < u) (hv : 0 < v) (huv : u ^ 2 - (c : ℤ) * (b : ℤ) * v ^ 2 = 1) :
    ∃ (r : ℝ) (hr : 1 < r),
      scale3GL ha hc hb * intToRealGL (pellHypGL 1 c b u v huv) * (scale3GL ha hc hb)⁻¹ =
        spinHom' ⟨boostTwoGL (by linarith : r ≠ 0),
          boostTwoGL_mem_slTwo (by linarith : r ≠ 0)⟩ := by
  obtain ⟨r, hr, hsq_r4, hsq_r4m⟩ := pell_r_identities hc hb hu hv huv
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 (Nat.cast_pos.2 ha)
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 (Nat.cast_pos.2 hc)
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 (Nat.cast_pos.2 hb)
  have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt (Nat.cast_nonneg c)
  have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt (Nat.cast_nonneg b)
  refine ⟨r, hr, Units.ext ?_⟩; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scale3GL, diagGL, pellHypGL, pellHypMat, spinHom', spinMat', boostTwoGL,
      Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hsa.ne', hsc.ne', hsb.ne', (by linarith : r ≠ 0)]
  all_goals
    first
    | ring1
    | linear_combination -2 * hsq_r4
    | linear_combination -4 * hsq_r4
    | linear_combination -2 * Real.sqrt b * hsq_r4m - 4 * Real.sqrt c * (v : ℝ) * r ^ 2 * hsq_b
    | linear_combination -2 * Real.sqrt c * hsq_r4m - 4 * Real.sqrt b * (v : ℝ) * r ^ 2 * hsq_c

/-- Helper producing the `2`-generator integer subgroup for `(a, c, b)` when `a * b` is a square or
neither `a * b` nor `c * b` is a square. -/
private lemma exists_twoGen_weighted3_base {a c b : ℕ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b)
    (hcase : IsSquare (a * b) ∨ (¬ IsSquare (a * b) ∧ ¬ IsSquare (c * b))) :
    ∃ g₁ g₂ : GL (Fin 3) ℤ,
      let Γ := Subgroup.closure ({g₁, g₂} : Set (GL (Fin 3) ℤ))
      let S := scale3GL ha hc hb
      let Γ' := (Γ.map intToRealGL).map (MulAut.conj S).toMonoidHom
      Γ' ≤ spinHom'.range ∧ spinHom'.range ≤ zariskiClosureGL Γ' ∧
      IsZariskiConnected (glMatrixSet (zariskiClosureGL Γ')) ∧
      HasNoCompactFactors (zariskiClosureGL Γ') := by
  let S := scale3GL ha hc hb
  have htransfer : ∀ (g₁ g₂ : GL (Fin 3) ℤ) (a₁ a₂ : GL (Fin 2) ℝ)
      (ha₁ : a₁ ∈ slTwoSubgroup) (ha₂ : a₂ ∈ slTwoSubgroup),
      slTwoSubgroup ≤ zariskiClosureGL (Subgroup.closure ({a₁, a₂} : Set (GL (Fin 2) ℝ))) →
      S * intToRealGL g₁ * S⁻¹ = spinHom' ⟨a₁, ha₁⟩ →
      S * intToRealGL g₂ * S⁻¹ = spinHom' ⟨a₂, ha₂⟩ →
      let Γ := Subgroup.closure ({g₁, g₂} : Set (GL (Fin 3) ℤ))
      let Γ' := (Γ.map intToRealGL).map (MulAut.conj S).toMonoidHom
      Γ' ≤ spinHom'.range ∧ spinHom'.range ≤ zariskiClosureGL Γ' ∧
      IsZariskiConnected (glMatrixSet (zariskiClosureGL Γ')) ∧
      HasNoCompactFactors (zariskiClosureGL Γ') := by
    intro g₁ g₂ a₁ a₂ ha₁ ha₂ hdense h₁ h₂
    let Δ := Subgroup.closure ({a₁, a₂} : Set (GL (Fin 2) ℝ))
    have hΔSL : Δ ≤ slTwoSubgroup := (Subgroup.closure_le _).2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact ha₁
      · exact ha₂
    have hbd : BorelDensityProp slTwoSubgroup Δ := ⟨hΔSL, hdense⟩
    have hΓ'_eq : ((Subgroup.closure ({g₁, g₂} : Set (GL (Fin 3) ℤ))).map intToRealGL).map
        (MulAut.conj S).toMonoidHom = (Δ.subgroupOf slTwoSubgroup).map spinHom' := by
      let target := Subgroup.closure ({S * intToRealGL g₁ * S⁻¹,
        S * intToRealGL g₂ * S⁻¹} : Set (GL (Fin 3) ℝ))
      have hΓ'_cl : ((Subgroup.closure ({g₁, g₂} : Set (GL (Fin 3) ℤ))).map intToRealGL).map
          (MulAut.conj S).toMonoidHom = target := by
        rw [MonoidHom.map_closure, MonoidHom.map_closure, ← Set.image_comp]
        congr 1; ext x; simp [MulAut.conj_apply]
      rw [hΓ'_cl]; refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
      · rintro _ (rfl | rfl)
        · exact ⟨⟨a₁, ha₁⟩, Subgroup.subset_closure (by simp), h₁.symm⟩
        · exact ⟨⟨a₂, ha₂⟩, Subgroup.subset_closure (by simp), h₂.symm⟩
      · rintro _ ⟨g, hg, rfl⟩
        have hcl : Δ ≤ (target.comap spinHom').map slTwoSubgroup.subtype := by
          rw [Subgroup.closure_le]; intro x hx; rcases hx with rfl | rfl
          · exact ⟨⟨x, ha₁⟩, by
              change spinHom' ⟨x, ha₁⟩ ∈ target; rw [← h₁]; exact Subgroup.subset_closure (by simp),
              rfl⟩
          · exact ⟨⟨x, ha₂⟩, by
              change spinHom' ⟨x, ha₂⟩ ∈ target; rw [← h₂]; exact Subgroup.subset_closure (by simp),
              rfl⟩
        obtain ⟨y, hy, hyEq⟩ := hcl hg; exact (Subtype.ext hyEq : y = g) ▸ hy
    have hrange := hbd.range_of_isPolyGroupHom isPolyGroupHom_spinHom'
    dsimp only; rw [hΓ'_eq]
    exact ⟨hrange.1, hrange.2,
      isZariskiConnected_zariskiClosure_image_of_isPolyGroupHom
        isZariskiConnected_slTwoSubgroup hbd.1 hbd.2 isPolyGroupHom_spinHom',
      hasNoCompactFactors_zariskiClosure_image_of_isPolyGroupHom
        hasNoCompactFactors_slTwoSubgroup hbd.1 hbd.2 isPolyGroupHom_spinHom'⟩
  rcases hcase with ⟨m, hm⟩ | ⟨hnsab, hnscb⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hm; exact absurd hm (Nat.mul_pos ha hb).ne'
    let s₀ : ℝ := 2 * (m : ℝ) * (Real.sqrt a * Real.sqrt c)
    have hs₀ : s₀ ≠ 0 := (show 0 < s₀ by
      have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 (Nat.cast_pos.2 ha)
      have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 (Nat.cast_pos.2 hc)
      dsimp only [s₀]; positivity).ne'
    exact ⟨unipWeightedGL true a c m, unipWeightedGL false a c m,
      htransfer _ _ (transvGL true s₀) (transvGL false s₀) (transvGL_mem_slTwo true s₀)
        (transvGL_mem_slTwo false s₀) (slTwoSubgroup_le_zariskiClosure_transvections hs₀)
        (conj_unipWeightedGL true ha hc hb hm) (conj_unipWeightedGL false ha hc hb hm)⟩
  · have hns_int : ∀ {n : ℕ}, ¬ IsSquare n → ¬ IsSquare (n : ℤ) := fun hns ⟨k, hk⟩ ↦
      hns ⟨k.natAbs, by zify; simpa [Int.natAbs_mul_self] using hk⟩
    obtain ⟨sol₁, h1x, h1y⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
      (by exact_mod_cast Nat.mul_pos ha hb : (0 : ℤ) < (a * b : ℕ)) (hns_int hnsab)
    obtain ⟨sol₂, h2x, h2y⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
      (by exact_mod_cast Nat.mul_pos hc hb : (0 : ℤ) < (c * b : ℕ)) (hns_int hnscb)
    have huv₁ : sol₁.x ^ 2 - (a : ℤ) * (b : ℤ) * sol₁.y ^ 2 = 1 := by
      simpa [Nat.cast_mul] using sol₁.prop
    have huv₂ : sol₂.x ^ 2 - (c : ℤ) * (b : ℤ) * sol₂.y ^ 2 = 1 := by
      simpa [Nat.cast_mul] using sol₂.prop
    obtain ⟨r₁, hr₁, hconj₁⟩ := conj_pellHyp02GL ha hc hb h1x h1y huv₁
    obtain ⟨r₂, hr₂, hconj₂⟩ := conj_pellHyp12GL ha hc hb h2x h2y huv₂
    exact ⟨pellHypGL 0 a b sol₁.x sol₁.y huv₁, pellHypGL 1 c b sol₂.x sol₂.y huv₂,
      htransfer _ _ (diagTwoGL (by linarith : r₁ ≠ 0)) (boostTwoGL (by linarith : r₂ ≠ 0))
        (diagTwoGL_mem_slTwo _) (boostTwoGL_mem_slTwo _)
        (slTwoSubgroup_le_zariskiClosure_diag_boost hr₁ hr₂) hconj₁ hconj₂⟩

/-- Every positive integer triple `(a, c, b)` admits a `2`-generator integer subgroup of
`GL (Fin 3) ℤ` whose conjugate by `scale3GL ha hc hb` lies in `SO(2, 1)(ℝ)`, has Zariski-connected
and compact-factor-free Zariski closure, and acts irreducibly on `ℝ^3`. -/
private lemma exists_twoGen_weighted3 {a c b : ℕ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) :
    ∃ g₁ g₂ : GL (Fin 3) ℤ,
      let Γ := Subgroup.closure ({g₁, g₂} : Set (GL (Fin 3) ℤ))
      let S := scale3GL ha hc hb
      let Γ' := (Γ.map intToRealGL).map (MulAut.conj S).toMonoidHom
      Γ' ≤ specialOrthogonalPQ 2 1 ∧
      IsZariskiConnected (glMatrixSet (zariskiClosureGL Γ')) ∧
      HasNoCompactFactors (zariskiClosureGL Γ') ∧
      IsIrreducibleLinearAction (zariskiClosureGL Γ') := by
  by_cases h1 : IsSquare (a * b) ∨ (¬ IsSquare (a * b) ∧ ¬ IsSquare (c * b))
  · obtain ⟨g₁, g₂, hle, hdense, hconn, hncf⟩ := exists_twoGen_weighted3_base ha hc hb h1
    refine ⟨g₁, g₂, hle.trans ?_, hconn, hncf, isIrreducibleLinearAction_spinHom'_range.mono hdense⟩
    rintro _ ⟨g, rfl⟩; exact spinHom'_mem_specialOrthogonalPQ g
  · obtain ⟨g₁, g₂, hle, hdense, hconn, hncf⟩ :=
      exists_twoGen_weighted3_base hc ha hb (Or.inl (by tauto))
    let P_mat : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0
    have hP_sq : P_mat * P_mat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P_mat, Matrix.mul_apply]
    let P_int : GL (Fin 3) ℤ := ⟨P_mat, P_mat, hP_sq, hP_sq⟩
    let P : GL (Fin 3) ℝ := intToRealGL P_int
    have hP_scale : scale3GL ha hc hb * P = P * scale3GL hc ha hb := Units.ext <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, P_int, P_mat, scale3GL, diagGL, Matrix.mul_apply]
    have hP_inv : P⁻¹ = P := inv_eq_of_mul_eq_one_right (by
      rw [← map_mul, show P_int * P_int = 1 from Units.ext hP_sq, map_one])
    have hP_conj : ∀ h : GL (Fin 3) ℤ,
        scale3GL ha hc hb * intToRealGL (P_int * h * P_int⁻¹) * (scale3GL ha hc hb)⁻¹ =
          P * (scale3GL hc ha hb * intToRealGL h * (scale3GL hc ha hb)⁻¹) * P⁻¹ := fun h ↦ by
      have h2 : P⁻¹ * (scale3GL ha hc hb)⁻¹ = (scale3GL hc ha hb)⁻¹ * P⁻¹ := by
        rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, hP_scale]
      simp only [map_mul, map_inv]
      calc scale3GL ha hc hb * (P * intToRealGL h * P⁻¹) * (scale3GL ha hc hb)⁻¹
          = (scale3GL ha hc hb * P) * intToRealGL h * (P⁻¹ * (scale3GL ha hc hb)⁻¹) := by group
        _ = (P * scale3GL hc ha hb) * intToRealGL h * ((scale3GL hc ha hb)⁻¹ * P⁻¹) := by
            rw [hP_scale, h2]
        _ = P * (scale3GL hc ha hb * intToRealGL h * (scale3GL hc ha hb)⁻¹) * P⁻¹ := by group
    let Γ₀' := ((Subgroup.closure ({g₁, g₂} : Set (GL (Fin 3) ℤ))).map intToRealGL).map
      (MulAut.conj (scale3GL hc ha hb)).toMonoidHom
    have hΓ'_eq :
        ((Subgroup.closure ({P_int * g₁ * P_int⁻¹, P_int * g₂ * P_int⁻¹} : Set (GL (Fin 3) ℤ))).map
          intToRealGL).map (MulAut.conj (scale3GL ha hc hb)).toMonoidHom =
          Γ₀'.map (MulAut.conj P).toMonoidHom := by
      dsimp only [Γ₀']; simp only [MonoidHom.map_closure, ← Set.image_comp]; congr 1; ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Function.comp_apply,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply, exists_eq_or_imp, exists_eq_left]
      rw [hP_conj g₁, hP_conj g₂]
    have hP_so : ∀ x ∈ specialOrthogonalPQ 2 1, P * x * P⁻¹ ∈ specialOrthogonalPQ 2 1 := by
      intro x hx; rw [mem_specialOrthogonalPQ_iff] at hx ⊢
      have hPT : (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = P := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [P, P_int, P_mat]
      have hPJ : (P : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (signatureDiagWeights 2 1) * P =
          Matrix.diagonal (signatureDiagWeights 2 1) := by
        have hw0 : signatureDiagWeights 2 1 0 = 1 := signatureDiagWeights_castAdd 2 1 0
        have hw1 : signatureDiagWeights 2 1 1 = 1 := signatureDiagWeights_castAdd 2 1 1
        have hw2 : signatureDiagWeights 2 1 2 = -1 := signatureDiagWeights_natAdd 2 1 0
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, P_int, P_mat, Matrix.mul_apply, hw0, hw1, hw2]
      have hPdet : (P : Matrix (Fin 3) (Fin 3) ℝ).det = -1 := by
        rw [Matrix.det_fin_three]; simp [P, P_int, P_mat]
      refine ⟨?_, by simp [hP_inv, hPdet, hx.2]⟩
      calc ((P * x * P⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
            Matrix.diagonal (signatureDiagWeights 2 1) *
            ((P * x * P⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
          = (P : Matrix (Fin 3) (Fin 3) ℝ) * ((x : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
              ((P : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (signatureDiagWeights 2 1) * P) *
              (x : Matrix (Fin 3) (Fin 3) ℝ)) * P := by
            simp only [hP_inv, Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul, hPT,
              Matrix.mul_assoc]
        _ = Matrix.diagonal (signatureDiagWeights 2 1) := by rw [hPJ, hx.1, hPJ]
    refine ⟨P_int * g₁ * P_int⁻¹, P_int * g₂ * P_int⁻¹, ?_, ?_, ?_, ?_⟩
    · rw [hΓ'_eq]; rintro _ ⟨x, hx, rfl⟩
      obtain ⟨g, rfl⟩ := hle hx; exact hP_so _ (spinHom'_mem_specialOrthogonalPQ g)
    · rw [hΓ'_eq, zariskiClosureGL_conj, isZariskiConnected_conj]; exact hconn
    · rw [hΓ'_eq, zariskiClosureGL_conj, hasNoCompactFactors_conj]; exact hncf
    · rw [hΓ'_eq, zariskiClosureGL_conj, isIrreducibleLinearAction_conj]
      exact isIrreducibleLinearAction_spinHom'_range.mono hdense

end WeightedThreeDim

/-! ## Embedding Coordinate Triples and General Signature `(p, q)` Theorem -/

section GeneralSignature

private def embedTripleMat {N : ℕ} {R : Type*} [Zero R] [One R]
    (k : Fin 3 → Fin N) (A : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun a b ↦
    if a = k 0 ∧ b = k 0 then A 0 0 else if a = k 0 ∧ b = k 1 then A 0 1
    else if a = k 0 ∧ b = k 2 then A 0 2 else if a = k 1 ∧ b = k 0 then A 1 0
    else if a = k 1 ∧ b = k 1 then A 1 1 else if a = k 1 ∧ b = k 2 then A 1 2
    else if a = k 2 ∧ b = k 0 then A 2 0 else if a = k 2 ∧ b = k 1 then A 2 1
    else if a = k 2 ∧ b = k 2 then A 2 2 else if a = b then 1 else 0

private lemma embedTripleMat_apply_k {N : ℕ} {R : Type*} [Zero R] [One R]
    {k : Fin 3 → Fin N} (hk : Function.Injective k) (A : Matrix (Fin 3) (Fin 3) R)
    (i j : Fin 3) : embedTripleMat k A (k i) (k j) = A i j := by
  have h01 : k 0 ≠ k 1 := hk.ne (by decide); have h02 : k 0 ≠ k 2 := hk.ne (by decide)
  have h12 : k 1 ≠ k 2 := hk.ne (by decide)
  fin_cases i <;> fin_cases j <;>
    simp [embedTripleMat, h01, h02, h12, h01.symm, h02.symm, h12.symm]

private lemma embedTripleMat_apply_off {N : ℕ} {R : Type*} [Zero R] [One R]
    {k : Fin 3 → Fin N} (A : Matrix (Fin 3) (Fin 3) R) {a b : Fin N}
    (h : (∀ i : Fin 3, a ≠ k i) ∨ (∀ j : Fin 3, b ≠ k j)) :
    embedTripleMat k A a b = if a = b then 1 else 0 := by
  rcases h with h | h <;> simp [embedTripleMat, h 0, h 1, h 2]

private lemma sum_split_three {N : ℕ} {R : Type*} [AddCommMonoid R]
    {k : Fin 3 → Fin N} (hk : Function.Injective k) (f : Fin N → R) :
    ∑ x : Fin N, f x = f (k 0) + f (k 1) + f (k 2) +
      ∑ x ∈ ((Finset.univ.erase (k 0)).erase (k 1)).erase (k 2), f x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (k 0)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hk.ne (by decide), Finset.mem_univ (k 1)⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hk.ne (by decide),
      Finset.mem_erase.2 ⟨hk.ne (by decide), Finset.mem_univ (k 2)⟩⟩)]
  ac_rfl

private lemma mem_erase_three_ne {N : ℕ} {k : Fin 3 → Fin N} {x : Fin N}
    (hx : x ∈ ((Finset.univ.erase (k 0)).erase (k 1)).erase (k 2)) : ∀ i : Fin 3, x ≠ k i := by
  have h2 := (Finset.mem_erase.1 hx).1
  have h1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
  have h0 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).1
  intro i; fin_cases i <;> assumption

private lemma embedTripleMat_sum_rest {N : ℕ} {R : Type*} [CommRing R]
    (k : Fin 3 → Fin N) (w : Fin N → R) (A B : Matrix (Fin 3) (Fin 3) R) (a b : Fin N) :
    ∑ x ∈ ((Finset.univ.erase (k 0)).erase (k 1)).erase (k 2),
        embedTripleMat k A a x * (w x * embedTripleMat k B x b) =
      if (∀ i : Fin 3, a ≠ k i) ∧ a = b then w a else 0 := by
  have hrew : ∀ x ∈ ((Finset.univ.erase (k 0)).erase (k 1)).erase (k 2),
      embedTripleMat k A a x * (w x * embedTripleMat k B x b) =
      if x = a ∧ a = b then w a else 0 := fun x hx ↦ by
    have hxall := mem_erase_three_ne hx
    rw [embedTripleMat_apply_off A (Or.inr hxall), embedTripleMat_apply_off B (Or.inl hxall)]
    by_cases hxa : x = a
    · subst hxa; by_cases hab : x = b <;> simp [hab]
    · simp [hxa, Ne.symm hxa]
  rw [Finset.sum_congr rfl hrew]; by_cases hab : a = b
  · subst hab; by_cases ha : ∀ i : Fin 3, a ≠ k i
    · have hmem : a ∈ ((Finset.univ.erase (k 0)).erase (k 1)).erase (k 2) :=
        Finset.mem_erase.2 ⟨ha 2, Finset.mem_erase.2 ⟨ha 1, Finset.mem_erase.2
          ⟨ha 0, Finset.mem_univ a⟩⟩⟩
      simp [ha, Finset.sum_ite_eq', hmem]
    · simp only [ha, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun x hx ↦ by
        simp [show x ≠ a from fun h ↦ ha (h ▸ mem_erase_three_ne hx)]
  · simp [hab]

private lemma embedTripleMat_one {N : ℕ} {R : Type*} [Zero R] [One R]
    {k : Fin 3 → Fin N} (hk : Function.Injective k) :
    embedTripleMat k (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  ext a b; by_cases ha : ∃ i : Fin 3, a = k i
  · obtain ⟨i, rfl⟩ := ha; by_cases hb : ∃ j : Fin 3, b = k j
    · obtain ⟨j, rfl⟩ := hb; rw [embedTripleMat_apply_k hk, Matrix.one_apply, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij, hk.eq_iff]
    · push Not at hb; rw [embedTripleMat_apply_off _ (Or.inr hb), Matrix.one_apply]
  · push Not at ha; rw [embedTripleMat_apply_off _ (Or.inl ha), Matrix.one_apply]

private lemma embedTripleMat_mul {N : ℕ} {R : Type*} [CommRing R]
    {k : Fin 3 → Fin N} (hk : Function.Injective k) (A B : Matrix (Fin 3) (Fin 3) R) :
    embedTripleMat k (A * B) = embedTripleMat k A * embedTripleMat k B := by
  ext a b; rw [Matrix.mul_apply, sum_split_three hk]
  have hrest := embedTripleMat_sum_rest k (fun _ ↦ (1 : R)) A B a b
  simp only [one_mul] at hrest; rw [hrest]
  by_cases ha : ∃ i : Fin 3, a = k i
  · obtain ⟨i, rfl⟩ := ha
    simp only [show ¬ ∀ r : Fin 3, k i ≠ k r from fun h ↦ h i rfl, false_and, ↓reduceIte, add_zero]
    by_cases hb : ∃ j : Fin 3, b = k j
    · obtain ⟨j, rfl⟩ := hb
      simp only [embedTripleMat_apply_k hk, Matrix.mul_apply, Fin.sum_univ_three]
    · push Not at hb
      simp only [embedTripleMat_apply_off _ (Or.inr hb), (hb 0).symm, (hb 1).symm, (hb 2).symm,
        (hb i).symm, ↓reduceIte, mul_zero, add_zero]
  · push Not at ha
    simp [embedTripleMat_apply_off _ (Or.inl ha), ha]

private lemma embedTripleMat_det {N : ℕ} {R : Type*} [CommRing R]
    {k : Fin 3 → Fin N} (hk : Function.Injective k) (A : Matrix (Fin 3) (Fin 3) R) :
    (embedTripleMat k A).det = A.det := by
  let P : Fin N → Prop := fun x ↦ ∃ i : Fin 3, x = k i
  classical
  let e : {x : Fin N // P x} ⊕ {x : Fin N // ¬ P x} ≃ Fin N := Equiv.sumCompl P
  have hblock : (embedTripleMat k A).submatrix e e = Matrix.fromBlocks
      (Matrix.of fun a b : {x : Fin N // P x} ↦ embedTripleMat k A a.1 b.1) 0 0 1 := by
    ext a b; rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩
    · rfl
    · have hb' : ∀ j : Fin 3, b ≠ k j := fun j hj ↦ hb ⟨j, hj⟩
      simp [e, embedTripleMat_apply_off A (Or.inr hb'), show a ≠ b from fun h ↦ hb (h ▸ ha)]
    · have ha' : ∀ i : Fin 3, a ≠ k i := fun i hi ↦ ha ⟨i, hi⟩
      simp [e, embedTripleMat_apply_off A (Or.inl ha'), show a ≠ b from fun h ↦ ha (h.symm ▸ hb)]
    · have ha' : ∀ i : Fin 3, a ≠ k i := fun i hi ↦ ha ⟨i, hi⟩
      simp [e, embedTripleMat_apply_off A (Or.inl ha'), Matrix.one_apply, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]
  let f : Fin 3 ≃ {x : Fin N // P x} := Equiv.ofBijective (fun i ↦ ⟨k i, i, rfl⟩)
    ⟨fun _ _ h ↦ hk (congrArg Subtype.val h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi.symm⟩⟩
  rw [← Matrix.det_submatrix_equiv_self f]; congr 1; ext i j
  exact embedTripleMat_apply_k hk A i j

private lemma embedTripleMat_transpose {N : ℕ} {R : Type*} [Zero R] [One R]
    {k : Fin 3 → Fin N} (hk : Function.Injective k) (A : Matrix (Fin 3) (Fin 3) R) :
    (embedTripleMat k A)ᵀ = embedTripleMat k Aᵀ := by
  ext a b; rw [Matrix.transpose_apply]; by_cases ha : ∃ i : Fin 3, a = k i
  · obtain ⟨i, rfl⟩ := ha; by_cases hb : ∃ j : Fin 3, b = k j
    · obtain ⟨j, rfl⟩ := hb; rw [embedTripleMat_apply_k hk, embedTripleMat_apply_k hk]; rfl
    · push Not at hb
      rw [embedTripleMat_apply_off _ (Or.inl hb), embedTripleMat_apply_off _ (Or.inr hb)]
      simp only [eq_comm]
  · push Not at ha
    rw [embedTripleMat_apply_off _ (Or.inr ha), embedTripleMat_apply_off _ (Or.inl ha)]
    simp only [eq_comm]

private lemma embedTripleMat_mul_diagonal {N : ℕ} {R : Type*} [CommRing R]
    {k : Fin 3 → Fin N} (hk : Function.Injective k) (w : Fin N → R)
    (A : Matrix (Fin 3) (Fin 3) R)
    (horth : Aᵀ * Matrix.diagonal (w ∘ k) * A = Matrix.diagonal (w ∘ k)) :
    (embedTripleMat k A)ᵀ * Matrix.diagonal w * embedTripleMat k A = Matrix.diagonal w := by
  rw [embedTripleMat_transpose hk, Matrix.mul_assoc]
  ext a b; rw [Matrix.mul_apply, sum_split_three hk]
  simp_rw [Matrix.diagonal_mul]; rw [embedTripleMat_sum_rest k w Aᵀ A a b]
  by_cases ha : ∃ i : Fin 3, a = k i
  · obtain ⟨i, rfl⟩ := ha
    simp only [show ¬ ∀ r : Fin 3, k i ≠ k r from fun h ↦ h i rfl, false_and, ↓reduceIte, add_zero]
    by_cases hb : ∃ j : Fin 3, b = k j
    · obtain ⟨j, rfl⟩ := hb; simp only [embedTripleMat_apply_k hk]
      have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M i j) horth
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three] at hij
      simp only [Matrix.diagonal_mul, Function.comp_apply, Matrix.diagonal_apply] at hij ⊢
      by_cases h : i = j
      · subst h; simp only [↓reduceIte] at hij ⊢; linear_combination hij
      · simp only [h, hk.ne h, ↓reduceIte] at hij ⊢; linear_combination hij
    · push Not at hb
      simp [embedTripleMat_apply_off _ (Or.inr hb), (hb 0).symm, (hb 1).symm, (hb 2).symm,
        (hb i).symm]
  · push Not at ha
    simp [embedTripleMat_apply_off _ (Or.inl ha), ha, Matrix.diagonal_apply]

private def embedTripleGL {N : ℕ} {R : Type*} [CommRing R]
    {k : Fin 3 → Fin N} (hk : Function.Injective k) : GL (Fin 3) R →* GL (Fin N) R where
  toFun g :=
    { val := embedTripleMat k (g : Matrix (Fin 3) (Fin 3) R)
      inv := embedTripleMat k ((g⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)
      val_inv := by rw [← embedTripleMat_mul hk, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, embedTripleMat_one hk]
      inv_val := by rw [← embedTripleMat_mul hk, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, embedTripleMat_one hk] }
  map_one' := Units.ext (embedTripleMat_one hk)
  map_mul' a b := Units.ext (embedTripleMat_mul hk (a : Matrix (Fin 3) (Fin 3) R)
    (b : Matrix (Fin 3) (Fin 3) R))

private lemma isPolyMatrixMap_embedTripleMat {N : ℕ} (k : Fin 3 → Fin N) :
    IsPolyMatrixMap (embedTripleMat (R := ℝ) k) := by
  refine ⟨fun a b ↦
    if a = k 0 ∧ b = k 0 then X (0, 0) else if a = k 0 ∧ b = k 1 then X (0, 1)
    else if a = k 0 ∧ b = k 2 then X (0, 2) else if a = k 1 ∧ b = k 0 then X (1, 0)
    else if a = k 1 ∧ b = k 1 then X (1, 1) else if a = k 1 ∧ b = k 2 then X (1, 2)
    else if a = k 2 ∧ b = k 0 then X (2, 0) else if a = k 2 ∧ b = k 1 then X (2, 1)
    else if a = k 2 ∧ b = k 2 then X (2, 2) else if a = b then 1 else 0, fun A a b ↦ ?_⟩
  simp only [embedTripleMat, Matrix.of_apply]; split_ifs <;> simp

private lemma intToRealGL_embedTripleGL {N : ℕ} {k : Fin 3 → Fin N} (hk : Function.Injective k)
    (g : GL (Fin 3) ℤ) :
    intToRealGL (embedTripleGL hk g) = embedTripleGL hk (intToRealGL g) := by
  apply Units.ext; ext a b
  change ((embedTripleMat k (g : Matrix (Fin 3) (Fin 3) ℤ) a b : ℤ) : ℝ) =
    embedTripleMat k (intToRealGL g : Matrix (Fin 3) (Fin 3) ℝ) a b
  simp only [embedTripleMat, Matrix.of_apply]; split_ifs <;> simp

private lemma embedTripleMat_mulVec {N : ℕ} {k : Fin 3 → Fin N} (hk : Function.Injective k)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin N → ℝ) :
    (∀ i : Fin 3, (embedTripleMat k A *ᵥ v) (k i) = (A *ᵥ (v ∘ k)) i) ∧
    (∀ x : Fin N, (∀ i : Fin 3, x ≠ k i) → (embedTripleMat k A *ᵥ v) x = v x) := by
  refine ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct]; rw [sum_split_three hk]
    have hrest : ∑ y ∈ ((Finset.univ.erase (k 0)).erase (k 1)).erase (k 2),
        embedTripleMat k A (k i) y * v y = 0 := Finset.sum_eq_zero fun y hy ↦ by
      rw [embedTripleMat_apply_off A (Or.inr (mem_erase_three_ne hy))]
      simp [(mem_erase_three_ne hy i).symm]
    rw [hrest, add_zero, Fin.sum_univ_three]
    simp only [embedTripleMat_apply_k hk, Function.comp_apply]
  · simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single x]
    · rw [embedTripleMat_apply_off A (Or.inl hx)]; simp
    · intro y _ hyx; rw [embedTripleMat_apply_off A (Or.inl hx)]; simp [hyx.symm]
    · intro h; exact absurd (Finset.mem_univ x) h

private lemma conj_embedTripleGL_scale {N : ℕ} {k : Fin 3 → Fin N} (hk : Function.Injective k)
    {d : Fin N → ℝ} (hd : ∀ x, d x ≠ 0) (g : GL (Fin 3) ℝ) :
    diagGL d hd * embedTripleGL hk g * (diagGL d hd)⁻¹ =
      embedTripleGL hk (diagGL (d ∘ k) (fun i ↦ hd (k i)) * g *
        (diagGL (d ∘ k) (fun i ↦ hd (k i)))⁻¹) := by
  apply Units.ext; ext a b
  have hL : ((diagGL d hd * embedTripleGL hk g * (diagGL d hd)⁻¹ : GL (Fin N) ℝ) :
      Matrix (Fin N) (Fin N) ℝ) a b = d a * embedTripleMat k g a b * (d b)⁻¹ := by
    simp [diagGL, embedTripleGL, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hL]; change d a * embedTripleMat k g a b * (d b)⁻¹ = embedTripleMat k _ a b
  by_cases ha : ∃ i : Fin 3, a = k i
  · obtain ⟨i, rfl⟩ := ha; by_cases hb : ∃ j : Fin 3, b = k j
    · obtain ⟨j, rfl⟩ := hb; rw [embedTripleMat_apply_k hk, embedTripleMat_apply_k hk]
      simp [diagGL, Matrix.diagonal_mul, Matrix.mul_diagonal]
    · push Not at hb
      rw [embedTripleMat_apply_off _ (Or.inr hb), embedTripleMat_apply_off _ (Or.inr hb)]
      simp [(hb i).symm]
  · push Not at ha
    rw [embedTripleMat_apply_off _ (Or.inl ha), embedTripleMat_apply_off _ (Or.inl ha)]
    by_cases hab : a = b
    · subst hab; simp [mul_inv_cancel₀ (hd a)]
    · simp [hab]

private structure IndefTriple (p q : ℕ) where
  k : Fin 3 → Fin (p + q)
  inj : Function.Injective k
  sign : Bool
  h0 : if sign then ∃ i : Fin p, k 0 = Fin.castAdd q i else ∃ j : Fin q, k 0 = Fin.natAdd p j
  h1 : if sign then ∃ i : Fin p, k 1 = Fin.castAdd q i else ∃ j : Fin q, k 1 = Fin.natAdd p j
  h2 : if sign then ∃ j : Fin q, k 2 = Fin.natAdd p j else ∃ i : Fin p, k 2 = Fin.castAdd q i

private lemma IndefTriple.weights_eq {p q : ℕ} (T : IndefTriple p q)
    (μ : Fin p → ℕ) (ν : Fin q → ℕ) (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) :
    ∃ (a c b : ℕ), 0 < a ∧ 0 < c ∧ 0 < b ∧
      (∀ i : Fin 3,
        Fin.addCases (fun r ↦ Real.sqrt (μ r)) (fun r ↦ Real.sqrt (ν r)) (T.k i) =
        ![Real.sqrt a, Real.sqrt c, Real.sqrt b] i) := by
  cases hsign : T.sign
  · have h0 := T.h0; have h1 := T.h1; have h2 := T.h2
    simp only [hsign, Bool.false_eq_true, ↓reduceIte] at h0 h1 h2
    obtain ⟨j₀, hj₀⟩ := h0; obtain ⟨j₁, hj₁⟩ := h1; obtain ⟨i₂, hi₂⟩ := h2
    exact ⟨ν j₀, ν j₁, μ i₂, hν j₀, hν j₁, hμ i₂, fun i ↦ by fin_cases i <;> simp [hj₀, hj₁, hi₂]⟩
  · have h0 := T.h0; have h1 := T.h1; have h2 := T.h2
    simp only [hsign, ↓reduceIte] at h0 h1 h2
    obtain ⟨i₀, hi₀⟩ := h0; obtain ⟨i₁, hi₁⟩ := h1; obtain ⟨j₂, hj₂⟩ := h2
    exact ⟨μ i₀, μ i₁, ν j₂, hμ i₀, hμ i₁, hν j₂, fun i ↦ by fin_cases i <;> simp [hi₀, hi₁, hj₂]⟩

private lemma fin_triple_injective {α : Type*} {x₀ x₁ x₂ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) : Function.Injective ![x₀, x₁, x₂] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> (first
    | rfl | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12
    | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12)

private lemma castAdd_ne_natAdd {p q : ℕ} (i : Fin p) (j : Fin q) :
    Fin.castAdd q i ≠ Fin.natAdd p j := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

private def mkPosTriple {p q : ℕ} {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) (j : Fin q) : IndefTriple p q :=
  ⟨![Fin.castAdd q i₁, Fin.castAdd q i₂, Fin.natAdd p j],
    fin_triple_injective (fun h ↦ hi (Fin.castAdd_injective p q h))
      (castAdd_ne_natAdd i₁ j) (castAdd_ne_natAdd i₂ j),
    true, ⟨i₁, rfl⟩, ⟨i₂, rfl⟩, ⟨j, rfl⟩⟩

private def mkNegTriple {p q : ℕ} {j₁ j₂ : Fin q} (hj : j₁ ≠ j₂) (i : Fin p) : IndefTriple p q :=
  ⟨![Fin.natAdd p j₁, Fin.natAdd p j₂, Fin.castAdd q i],
    fin_triple_injective (fun h ↦ hj (Fin.natAdd_injective q p h))
      (castAdd_ne_natAdd i j₁).symm (castAdd_ne_natAdd i j₂).symm,
    false, ⟨j₁, rfl⟩, ⟨j₂, rfl⟩, ⟨i, rfl⟩⟩

private lemma exists_indefTriple_containing_pair {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 3 ≤ p + q) (x y : Fin (p + q)) :
    ∃ T : IndefTriple p q, (∃ i : Fin 3, T.k i = x) ∧ (∃ j : Fin 3, T.k j = y) := by
  let i0 : Fin p := ⟨0, by omega⟩; let j0 : Fin q := ⟨0, by omega⟩
  have hother : ∀ {n : ℕ}, 2 ≤ n → ∀ a : Fin n, ∃ b : Fin n, a ≠ b := fun {n} hn a ↦ by
    by_cases h : a = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun heq ↦ by have := congrArg Fin.val (h.symm.trans heq); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h⟩
  refine Fin.addCases (fun ix ↦ ?_) (fun jx ↦ ?_) x <;>
    refine Fin.addCases (fun iy ↦ ?_) (fun jy ↦ ?_) y
  · by_cases hxy : ix = iy
    · subst hxy; by_cases hp2 : 2 ≤ p
      · obtain ⟨i', hi'⟩ := hother hp2 ix; exact ⟨mkPosTriple hi' j0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
      · obtain ⟨j', hj'⟩ := hother (by omega) j0; exact ⟨mkNegTriple hj' ix, ⟨2, rfl⟩, ⟨2, rfl⟩⟩
    · exact ⟨mkPosTriple hxy j0, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · by_cases hp2 : 2 ≤ p
    · obtain ⟨i', hi'⟩ := hother hp2 ix; exact ⟨mkPosTriple hi' jy, ⟨0, rfl⟩, ⟨2, rfl⟩⟩
    · obtain ⟨j', hj'⟩ := hother (by omega) jy; exact ⟨mkNegTriple hj' ix, ⟨2, rfl⟩, ⟨0, rfl⟩⟩
  · by_cases hp2 : 2 ≤ p
    · obtain ⟨i', hi'⟩ := hother hp2 iy; exact ⟨mkPosTriple hi' jx, ⟨2, rfl⟩, ⟨0, rfl⟩⟩
    · obtain ⟨j', hj'⟩ := hother (by omega) jx; exact ⟨mkNegTriple hj' iy, ⟨0, rfl⟩, ⟨2, rfl⟩⟩
  · by_cases hxy : jx = jy
    · subst hxy; by_cases hp2 : 2 ≤ p
      · obtain ⟨i', hi'⟩ := hother hp2 i0; exact ⟨mkPosTriple hi' jx, ⟨2, rfl⟩, ⟨2, rfl⟩⟩
      · obtain ⟨j', hj'⟩ := hother (by omega) jx; exact ⟨mkNegTriple hj' i0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨mkNegTriple hxy i0, ⟨0, rfl⟩, ⟨1, rfl⟩⟩

private lemma exists_triple_subgroup_data {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 3 ≤ p + q)
    {μ : Fin p → ℕ} {ν : Fin q → ℕ} (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j)
    (x y : Fin (p + q)) :
    let μR : Fin p → ℝ := fun i ↦ (μ i : ℝ)
    let νR : Fin q → ℝ := fun j ↦ (ν j : ℝ)
    let S := indefiniteScaleGL μR νR (fun i ↦ Nat.cast_pos.2 (hμ i)) (fun j ↦ Nat.cast_pos.2 (hν j))
    ∃ (T : IndefTriple p q) (g₁ g₂ : GL (Fin 3) ℤ),
      (∃ i : Fin 3, T.k i = x) ∧ (∃ j : Fin 3, T.k j = y) ∧
      let H := (Subgroup.closure ({g₁, g₂} : Set (GL (Fin 3) ℤ))).map (embedTripleGL T.inj)
      H.map intToRealGL ≤ specialOrthogonalIndefinite μR νR ∧
      IsZariskiConnected (glMatrixSet (zariskiClosureGL (H.map intToRealGL))) ∧
      HasNoCompactFactors (zariskiClosureGL (H.map intToRealGL)) ∧
      ∃ K : Subgroup (GL (Fin 3) ℝ),
        IsIrreducibleLinearAction K ∧
        K.map (embedTripleGL T.inj) ≤
          (zariskiClosureGL (H.map intToRealGL)).map (MulAut.conj S).toMonoidHom := by
  intro μR νR S
  have hμR : ∀ i, 0 < μR i := fun i ↦ Nat.cast_pos.2 (hμ i)
  have hνR : ∀ j, 0 < νR j := fun j ↦ Nat.cast_pos.2 (hν j)
  obtain ⟨T, hx, hy⟩ := exists_indefTriple_containing_pair hp hq hpq x y
  obtain ⟨a, c, b, ha, hc, hb, hd⟩ := T.weights_eq μ ν hμ hν
  obtain ⟨g₁, g₂, hso, hconn, hncf, hirr⟩ := exists_twoGen_weighted3 ha hc hb
  let Γ3 := Subgroup.closure ({g₁, g₂} : Set (GL (Fin 3) ℤ))
  let S3 := scale3GL ha hc hb
  let Γ3' := (Γ3.map intToRealGL).map (MulAut.conj S3).toMonoidHom
  let H := Γ3.map (embedTripleGL T.inj)
  let H' := (H.map intToRealGL).map (MulAut.conj S).toMonoidHom
  have hH'_eq : H' = Γ3'.map (embedTripleGL T.inj) := by
    let dN : Fin (p + q) → ℝ := Fin.addCases (fun i ↦ Real.sqrt (μR i)) (fun j ↦ Real.sqrt (νR j))
    have hdN : ∀ z, dN z ≠ 0 := Fin.addCases
      (fun i ↦ by simpa [dN] using (Real.sqrt_pos.2 (hμR i)).ne')
      (fun j ↦ by simpa [dN] using (Real.sqrt_pos.2 (hνR j)).ne')
    have hS3_eq : S3 = diagGL (dN ∘ T.k) (fun i ↦ hdN (T.k i)) := Units.ext <| by
      ext i j; simp only [S3, scale3GL, diagGL, Matrix.diagonal_apply, Function.comp_apply]
      by_cases hij : i = j
      · subst hij; simp [dN, μR, νR, hd i]
      · simp [hij]
    have hcomm : ∀ g : GL (Fin 3) ℤ,
        S * intToRealGL (embedTripleGL T.inj g) * S⁻¹ =
          embedTripleGL T.inj (S3 * intToRealGL g * S3⁻¹) := fun g ↦ by
      rw [intToRealGL_embedTripleGL, show S = diagGL dN hdN from Units.ext rfl, hS3_eq]
      exact conj_embedTripleGL_scale T.inj hdN (intToRealGL g)
    ext z; simp only [H', H, Γ3', Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact ⟨S3 * intToRealGL g * S3⁻¹, ⟨intToRealGL g, ⟨g, hg, rfl⟩, rfl⟩, (hcomm g).symm⟩
    · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact ⟨intToRealGL (embedTripleGL T.inj g), ⟨embedTripleGL T.inj g, ⟨g, hg, rfl⟩, rfl⟩,
        hcomm g⟩
  have hZ_conj : zariskiClosureGL H' =
      (zariskiClosureGL (H.map intToRealGL)).map (MulAut.conj S).toMonoidHom :=
    zariskiClosureGL_conj S (H.map intToRealGL)
  let ρ : zariskiClosureGL Γ3' →* GL (Fin (p + q)) ℝ :=
    (embedTripleGL T.inj).comp (zariskiClosureGL Γ3').subtype
  have hρ : IsPolyGroupHom ρ :=
    ⟨embedTripleMat T.k, isPolyMatrixMap_embedTripleMat T.k, fun _ ↦ rfl⟩
  have hH'_ρ : H' = (Γ3'.subgroupOf (zariskiClosureGL Γ3')).map ρ := by
    rw [hH'_eq]; ext u; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, ρ]
    exact ⟨fun ⟨v, hv, hEq⟩ ↦ ⟨⟨v, le_zariskiClosureGL _ hv⟩, hv, hEq⟩,
      fun ⟨v, hv, hEq⟩ ↦ ⟨v.1, hv, hEq⟩⟩
  have hH_so : H.map intToRealGL ≤ specialOrthogonalIndefinite μR νR := by
    intro g hg; rw [specialOrthogonalIndefinite_conj hμR hνR]
    have hg' : S * g * S⁻¹ ∈ H' := ⟨g, hg, rfl⟩
    rw [hH'_eq] at hg'; obtain ⟨v, hv, hveq⟩ := hg'
    change S * g * S⁻¹ ∈ specialOrthogonalPQ p q; rw [← hveq]
    have hv_so := hso hv; rw [mem_specialOrthogonalPQ_iff] at hv_so ⊢
    refine ⟨?_, by change (embedTripleMat T.k _).det = 1; rw [embedTripleMat_det T.inj, hv_so.2]⟩
    have hwk : signatureDiagWeights p q ∘ T.k =
        (fun i ↦ (if T.sign then (1 : ℝ) else -1) * signatureDiagWeights 2 1 i) := by
      have hw0 : signatureDiagWeights 2 1 0 = 1 := signatureDiagWeights_castAdd 2 1 0
      have hw1 : signatureDiagWeights 2 1 1 = 1 := signatureDiagWeights_castAdd 2 1 1
      have hw2 : signatureDiagWeights 2 1 2 = -1 := signatureDiagWeights_natAdd 2 1 0
      ext i; cases hsign : T.sign
      · have h0 := T.h0; have h1 := T.h1; have h2 := T.h2
        simp only [hsign, Bool.false_eq_true, ↓reduceIte] at h0 h1 h2
        obtain ⟨a₀, ha₀⟩ := h0; obtain ⟨a₁, ha₁⟩ := h1; obtain ⟨a₂, ha₂⟩ := h2
        fin_cases i <;> simp [ha₀, ha₁, ha₂, hw0, hw1, hw2, signatureDiagWeights_castAdd,
          signatureDiagWeights_natAdd]
      · have h0 := T.h0; have h1 := T.h1; have h2 := T.h2
        simp only [hsign, ↓reduceIte] at h0 h1 h2
        obtain ⟨a₀, ha₀⟩ := h0; obtain ⟨a₁, ha₁⟩ := h1; obtain ⟨a₂, ha₂⟩ := h2
        fin_cases i <;> simp [ha₀, ha₁, ha₂, hw0, hw1, hw2, signatureDiagWeights_castAdd,
          signatureDiagWeights_natAdd]
    have horth3 : (v : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        Matrix.diagonal (signatureDiagWeights p q ∘ T.k) * (v : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal (signatureDiagWeights p q ∘ T.k) := by
      rw [hwk]; cases T.sign
      · have hneg : Matrix.diagonal (fun i : Fin 3 ↦ (-1 : ℝ) * signatureDiagWeights 2 1 i) =
            -Matrix.diagonal (signatureDiagWeights 2 1) := by
          ext i j; by_cases h : i = j <;> simp [h]
        simp only [Bool.false_eq_true, ↓reduceIte, hneg, Matrix.mul_neg, Matrix.neg_mul, hv_so.1]
      · simp only [↓reduceIte, one_mul, hv_so.1]
    exact embedTripleMat_mul_diagonal T.inj (signatureDiagWeights p q) v horth3
  refine ⟨T, g₁, g₂, hx, hy, hH_so, ?_, ?_, zariskiClosureGL Γ3', hirr, ?_⟩
  · rw [← isZariskiConnected_conj S, ← hZ_conj, hH'_ρ]
    exact isZariskiConnected_zariskiClosure_image_of_isPolyGroupHom hconn
      (le_zariskiClosureGL Γ3') le_rfl hρ
  · rw [← hasNoCompactFactors_conj S, ← hZ_conj, hH'_ρ]
    exact hasNoCompactFactors_zariskiClosure_image_of_isPolyGroupHom hncf
      (le_zariskiClosureGL Γ3') le_rfl hρ
  · rw [← hZ_conj, hH'_ρ]
    rintro _ ⟨v, hv, rfl⟩
    exact ((borelDensityProp_zariskiClosureGL Γ3').range_of_isPolyGroupHom hρ).2 ⟨⟨v, hv⟩, rfl⟩

private lemma basis_mem_of_embedded_irred {N : ℕ} {k : Fin 3 → Fin N} (hk : Function.Injective k)
    {K : Subgroup (GL (Fin 3) ℝ)} (hKirr : IsIrreducibleLinearAction K)
    {W : Submodule ℝ (Fin N → ℝ)}
    (hK_W : ∀ g ∈ K, ∀ u ∈ W, (embedTripleGL hk g : Matrix (Fin N) (Fin N) ℝ) *ᵥ u ∈ W)
    {w : Fin N → ℝ} (hwW : w ∈ W) (hw_nz : ∃ i : Fin 3, w (k i) ≠ 0) :
    ∀ i : Fin 3, Pi.single (k i) (1 : ℝ) ∈ W := by
  obtain ⟨i₀, hi₀⟩ := hw_nz
  have hex_move : ∃ g ∈ K, (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (w ∘ k) ≠ w ∘ k := by
    by_contra hfix; push Not at hfix
    let L : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {w ∘ k}
    have hL_inv : ∀ g ∈ K, ∀ u ∈ L, (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u ∈ L := fun g hg u hu ↦ by
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [Matrix.mulVec_smul, hfix g hg]
      exact Submodule.smul_mem L t (Submodule.subset_span (Set.mem_singleton _))
    have hL_ne_bot : L ≠ ⊥ := fun hL ↦ hi₀ <| by
      have hm : w ∘ k ∈ (⊥ : Submodule ℝ (Fin 3 → ℝ)) :=
        hL ▸ Submodule.subset_span (Set.mem_singleton _)
      exact congrFun ((Submodule.mem_bot ℝ).1 hm) i₀
    have hL_top : L = ⊤ :=
      ((isIrreducibleLinearAction_iff.1 hKirr).2 L hL_inv).resolve_left hL_ne_bot
    have hle : Module.finrank ℝ (Fin 3 → ℝ) ≤ 1 := by
      have hne : w ∘ k ≠ 0 := fun h ↦ hi₀ (congrFun h i₀)
      simpa [finrank_top] using (hL_top ▸ (finrank_span_singleton hne).le :
        Module.finrank ℝ (⊤ : Submodule ℝ (Fin 3 → ℝ)) ≤ 1)
    rw [Module.finrank_fin_fun] at hle; omega
  obtain ⟨g₀, hg₀, hg₀_ne⟩ := hex_move
  let u₀ : Fin N → ℝ := (embedTripleGL hk g₀ : Matrix (Fin N) (Fin N) ℝ) *ᵥ w - w
  have hu₀W : u₀ ∈ W := W.sub_mem (hK_W g₀ hg₀ w hwW) hwW
  have hu₀_off : ∀ z : Fin N, (∀ i : Fin 3, z ≠ k i) → u₀ z = 0 := fun z hz ↦ by
    change (embedTripleMat k g₀ *ᵥ w) z - w z = 0
    rw [(embedTripleMat_mulVec hk g₀ w).2 z hz, sub_self]
  let emb : (Fin 3 → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun a ↦ ∑ i : Fin 3, a i • Pi.single (k i) (1 : ℝ)
      map_add' := fun a b ↦ by ext z; simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by ext z; simp [Finset.sum_apply, Finset.mul_sum, mul_assoc] }
  have hemb_k : ∀ (a : Fin 3 → ℝ) (j : Fin 3), emb a (k j) = a j := fun a j ↦ by
    dsimp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (hk.ne hij.symm)]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hemb_off : ∀ (a : Fin 3 → ℝ) (z : Fin N), (∀ i : Fin 3, z ≠ k i) → emb a z = 0 :=
    fun a z hz ↦ by
      dsimp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ ↦ by simp [Pi.single_eq_of_ne (hz i)]
  let U : Submodule ℝ (Fin 3 → ℝ) := W.comap emb
  have hU_inv : ∀ g ∈ K, ∀ a ∈ U, (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ a ∈ U := fun g hg a ha ↦ by
    have heq : (embedTripleGL hk g : Matrix (Fin N) (Fin N) ℝ) *ᵥ emb a =
        emb ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ a) := by
      ext z; by_cases hz : ∃ j : Fin 3, z = k j
      · obtain ⟨j, rfl⟩ := hz; change (embedTripleMat k g *ᵥ emb a) (k j) = _
        rw [(embedTripleMat_mulVec hk g (emb a)).1 j, hemb_k,
          show emb a ∘ k = a from funext (hemb_k a)]
      · push Not at hz; change (embedTripleMat k g *ᵥ emb a) z = _
        rw [(embedTripleMat_mulVec hk g (emb a)).2 z hz, hemb_off a z hz, hemb_off _ z hz]
    change emb ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ a) ∈ W; exact heq ▸ hK_W g hg (emb a) ha
  have hu₀_eq : emb (u₀ ∘ k) = u₀ := by
    ext z; by_cases hz : ∃ j : Fin 3, z = k j
    · obtain ⟨j, rfl⟩ := hz; exact hemb_k _ j
    · push Not at hz; rw [hemb_off _ z hz, hu₀_off z hz]
  have hU_ne_bot : U ≠ ⊥ := fun hU ↦ hg₀_ne <| by
    have hmem : u₀ ∘ k ∈ U := by change emb (u₀ ∘ k) ∈ W; rw [hu₀_eq]; exact hu₀W
    rw [hU] at hmem; ext j
    have hj : (embedTripleMat k g₀ *ᵥ w) (k j) - w (k j) = 0 :=
      congrFun ((Submodule.mem_bot ℝ).1 hmem) j
    rw [(embedTripleMat_mulVec hk g₀ w).1 j] at hj; exact sub_eq_zero.1 hj
  have hU_top : U = ⊤ :=
    ((isIrreducibleLinearAction_iff.1 hKirr).2 U hU_inv).resolve_left hU_ne_bot
  intro i
  have heq : emb (Pi.single i (1 : ℝ)) = Pi.single (k i) (1 : ℝ) := by
    ext z; by_cases hz : ∃ j : Fin 3, z = k j
    · obtain ⟨j, rfl⟩ := hz; rw [hemb_k, Pi.single_apply, Pi.single_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [h, hk.ne h]
    · push Not at hz; rw [hemb_off _ z hz, Pi.single_eq_of_ne (hz i)]
  exact heq ▸ (hU_top ▸ Submodule.mem_top : Pi.single i (1 : ℝ) ∈ U)

/-- Unconditional existence of an arithmetic orthogonal lattice for every positive-weighted
diagonal indefinite quadratic form `Q_{μ,ν}` with `1 ≤ p`, `1 ≤ q`, and `3 ≤ p + q`. -/
theorem hasArithmeticOrthogonalLattice {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 3 ≤ p + q)
    {μ : Fin p → ℕ} {ν : Fin q → ℕ} (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) :
    HasArithmeticOrthogonalLattice μ ν := by
  classical
  let μR : Fin p → ℝ := fun i ↦ (μ i : ℝ); let νR : Fin q → ℝ := fun j ↦ (ν j : ℝ)
  let S := indefiniteScaleGL μR νR (fun i ↦ Nat.cast_pos.2 (hμ i)) (fun j ↦ Nat.cast_pos.2 (hν j))
  choose T g₁ g₂ hxT hyT hH_so hH_conn hH_ncf K hKirr hKle using
    fun xy : Fin (p + q) × Fin (p + q) ↦ exists_triple_subgroup_data hp hq hpq hμ hν xy.1 xy.2
  let H : Fin (p + q) × Fin (p + q) → Subgroup (GL (Fin (p + q)) ℤ) := fun xy ↦
    (Subgroup.closure ({g₁ xy, g₂ xy} : Set (GL (Fin 3) ℤ))).map (embedTripleGL (T xy).inj)
  let Γ : Subgroup (GL (Fin (p + q)) ℤ) := ⨆ xy, H xy
  have hmap_iSup : Γ.map intToRealGL = ⨆ xy, (H xy).map intToRealGL :=
    Subgroup.map_iSup intToRealGL H
  have hfg : Group.FG Γ := Subgroup.FG.iSup H fun xy ↦ by
    have : (Subgroup.closure ({g₁ xy, g₂ xy} : Set (GL (Fin 3) ℤ))).FG :=
      Subgroup.isMulFG_iff.mpr ⟨{g₁ xy, g₂ xy}, by simp⟩
    exact inferInstance
  have hle_so : Γ.map intToRealGL ≤ specialOrthogonalIndefinite μR νR := by
    rw [hmap_iSup]; exact iSup_le hH_so
  have hne : Nonempty (Fin (p + q) × Fin (p + q)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hconn : IsZariskiConnected (glMatrixSet (zariskiClosureGL (Γ.map intToRealGL))) := by
    rw [hmap_iSup]; exact isZariskiConnected_zariskiClosureGL_iSup _ hH_conn
  have hncf : HasNoCompactFactors (zariskiClosureGL (Γ.map intToRealGL)) := by
    rw [hmap_iSup]; exact hasNoCompactFactors_zariskiClosureGL_iSup _ hH_ncf
  have hirr : IsIrreducibleLinearAction (zariskiClosureGL (Γ.map intToRealGL)) := by
    rw [← isIrreducibleLinearAction_conj S, isIrreducibleLinearAction_iff]
    refine ⟨by omega, fun W hW ↦ ?_⟩
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right; obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin (p + q), v x₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      have he_all : ∀ y : Fin (p + q), Pi.single y (1 : ℝ) ∈ W := fun y ↦ by
        obtain ⟨i₀, hi₀⟩ := hxT (x₀, y); obtain ⟨j₀, hj₀⟩ := hyT (x₀, y)
        have hK_W : ∀ g ∈ K (x₀, y), ∀ u ∈ W,
            (embedTripleGL (T (x₀, y)).inj g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *ᵥ u ∈ W := by
          intro g hg u hu; obtain ⟨z, hz, hEq⟩ := hKle (x₀, y) ⟨g, hg, rfl⟩
          exact hW _ ⟨z, zariskiClosureGL_mono
            (hmap_iSup ▸ le_iSup (fun r ↦ (H r).map intToRealGL) (x₀, y)) hz, hEq⟩ u hu
        simpa [hj₀] using basis_mem_of_embedded_irred (T (x₀, y)).inj (hKirr (x₀, y)) hK_W hvW
          ⟨i₀, hi₀.symm ▸ hx₀⟩ j₀
      rw [eq_top_iff]; intro x _
      rw [show x = ∑ y : Fin (p + q), x y • Pi.single y (1 : ℝ) by
        ext z; simp [Finset.sum_apply, Pi.single_apply]]
      exact W.sum_mem fun y _ ↦ W.smul_mem (x y) (he_all y)
  have hnt : Nontrivial Γ := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have htriv : Γ.map intToRealGL = ⊥ := by
      ext g; simp only [Subgroup.mem_map, Subgroup.mem_bot]
      refine ⟨fun ⟨γ, hγ, hEq⟩ ↦ hEq ▸ ?_, fun hg ↦ ⟨1, Γ.one_mem, by simp [hg]⟩⟩
      rw [show γ = 1 from congrArg Subtype.val (Subsingleton.elim (⟨γ, hγ⟩ : Γ) 1), map_one]
    have hcl_bot : zariskiClosureGL (Γ.map intToRealGL) = ⊥ := by
      rw [htriv]; apply zariskiClosureGL_eq_self_of_isClosed
      rw [show glMatrixSet (⊥ : Subgroup (GL (Fin (p + q)) ℝ)) = {1} by
        ext A; simp [mem_glMatrixSet_iff, eq_comm]]
      exact isMatrixZariskiClosed_singleton 1
    rw [hcl_bot, isIrreducibleLinearAction_iff] at hirr
    let e0 : Fin (p + q) → ℝ := Pi.single (⟨0, by omega⟩ : Fin (p + q)) (1 : ℝ)
    let L : Submodule ℝ (Fin (p + q) → ℝ) := Submodule.span ℝ {e0}
    rcases hirr.2 L (fun g hg v hv ↦ by rw [Subgroup.mem_bot.1 hg]; simpa using hv) with hbot | htop
    · have hm : e0 ∈ (⊥ : Submodule ℝ (Fin (p + q) → ℝ)) :=
        hbot ▸ Submodule.subset_span (Set.mem_singleton _)
      have h0 := congrFun ((Submodule.mem_bot ℝ).1 hm) ⟨0, by omega⟩; simp [e0] at h0
    · have hle : Module.finrank ℝ (Fin (p + q) → ℝ) ≤ 1 := by
        have hne : e0 ≠ 0 := fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [e0] at this
        simpa [finrank_top] using (htop ▸ (finrank_span_singleton hne).le :
          Module.finrank ℝ (⊤ : Submodule ℝ (Fin (p + q) → ℝ)) ≤ 1)
      rw [Module.finrank_fin_fun] at hle; omega
  exact ⟨Γ, hfg, hnt, hle_so, hconn, hncf, hirr⟩

/-- Unconditional existence of a finitely generated nontrivial subgroup `Γ ≤ GL (Fin (p + q)) ℤ`
preserving `indefiniteQuadForm`, whose real image is strongly irreducible with Zariski-connected,
compact-factor-free Zariski closure, for all `1 ≤ p`, `1 ≤ q`, `3 ≤ p + q` and positive integer
weights `μ`, `ν`. -/
theorem exists_fg_stronglyIrreducible_indefiniteQuadForm {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 3 ≤ p + q) {μ : Fin p → ℕ} {ν : Fin q → ℕ} (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) :
    ∃ Γ : Subgroup (GL (Fin (p + q)) ℤ),
      Group.FG Γ ∧ Nontrivial Γ ∧
      (∀ γ ∈ Γ, ∀ z : Fin (p + q) → ℝ,
        indefiniteQuadForm (fun i ↦ (μ i : ℝ)) (fun j ↦ (ν j : ℝ))
          ((intToRealGL γ : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *ᵥ z) =
        indefiniteQuadForm (fun i ↦ (μ i : ℝ)) (fun j ↦ (ν j : ℝ)) z) ∧
      IsStronglyIrreducible (Γ.map intToRealGL) ∧
      IsZariskiConnected (glMatrixSet (zariskiClosureGL (Γ.map intToRealGL))) ∧
      HasNoCompactFactors (zariskiClosureGL (Γ.map intToRealGL)) :=
  exists_fg_stronglyIrreducible_of_hasArithmeticOrthogonalLattice
    (hasArithmeticOrthogonalLattice hp hq hpq hμ hν)

end GeneralSignature

end RealMatrix
