module

public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Game.CloseTo
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

/-!
# Micciancio–Peikert trapdoor encryption: IND-CCA1 / IND-CCA2 without Gaussians

This module formalizes the chosen-ciphertext secure public-key encryption scheme of
[Micciancio and Peikert, *Trapdoors for Lattices*, Section 6.3][MicciancioPeikert2012] over the
power-of-two modulus `q = 2 ^ w`, on top of the gadget trapdoors of
`CslibFrontier.Crypto.Computational.LWE.Trapdoor` (`taggedMatrix`, `trapdoorLWE`, `invertLWE`).
All error distributions are bounded (uniform on integer intervals); no Gaussians are used.

* **FRD tag encoding.** For a monic irreducible `f ∈ 𝔽₂[X]` of degree `n`, the tag `u ∈ 𝔽₂ⁿ` is
  encoded as `H_u = ∑ᵢ uᵢ Cⁱ`, where `C` is the companion matrix of `f` lifted entrywise to
  `ZMod (2 ^ w)` (`frdMatrix`). Distinct tags have invertible differences
  (`frdMatrix_sub_isUnit`): modulo `2` the difference is the image of a nonzero element of the field
  `𝔽₂[X]/(f)`, and a matrix over `ZMod (2 ^ w)` is invertible iff it is invertible modulo `2`.
* **The tag-based scheme.** The public key is `(A = [Abar | -Abar R], u)` and the secret key is the
  trapdoor `R`. A bit `μ` is encrypted under tag `u` as
  `(b, c) = (sᵀ A_u + (e_bar, e₁), ⟨s, u⟩ + e₀ + μ ⌊q/2⌋)` with `A_u = [Abar | -Abar R + H_u G]`
  (`mp12Encrypt`). Decryption inverts `g_{A_u}` with the trapdoor, re-checks the LWE relation and
  the error bounds, and decodes (`mp12Decrypt`). Correctness holds with probability `1`
  (`mp12_correct`).
* **Punctured decryption.** Since decryption checks its answer, it agrees on every ciphertext with
  the trapdoor-free ideal decryption `mp12IdealDecrypt`; in particular the trapdoor of the
  punctured key `taggedMatrix w Abar R (-H_{u*})` decrypts exactly like the real key on all tags
  `u ≠ u*` (`mp12_punctured_decrypt_eq`).
* **Selective-tag CCA security** (`mp12_selectiveCCA1_advantage_le`, Theorem 6.3): the advantage is
  at most `2 · lhl + smudgingBound + Adv_LWE(mp12Reduction A)`, by the hops real key → punctured key
  (leftover-hash closeness of `(Abar, Abar R)` to uniform, used twice), `e₁ + e_bar R` → fresh `e₁`
  (interval smudging, `smudging_tv_le`), and LWE sample → uniform. The decryption oracle is
  available before *and* after the challenge (on tags different from the committed one), so the
  notion contains selective-tag IND-CCA1.
* **IND-CCA2** (`mp12_cca2_of_selectiveCCA1_and_strongOTS`, Section 6.2): signing the ciphertext
  with a strong one-time signature whose verification key is the tag (Canetti–Halevi–Katz) gives an
  IND-CCA2 scheme whose advantage is at most the selective-tag advantage plus the strong one-time
  forging advantage (`cca2_of_selTag_and_strongOTS`, generic in the tag-based scheme).
* **Non-vacuity** at `n = 2`, `f = X² + X + 1`, `w = 10` (`frdMatrix_sub_isUnit_example`,
  `exampleParams_valid`, `mp12_correct_example`).

## Modelling notes

* Games are concrete (`Cslib.Crypto.Experiment`). Selective-tag adversaries receive the decryption
  oracle as a function: its answers are determined by the public key (ideal decryption), so this is
  equivalent to oracle access for the statistical hops, and the LWE hop is an explicit reduction.
  The IND-CCA2 adversary instead makes `numQueries` adaptive queries; the challenge is delivered
  first, so all queries are post-challenge (queries equal to the challenge are refused).
* The leftover-hash step is a hypothesis `CloseTo (lhlReal P) uniform lhl` on the trapdoor sampler,
  and the LWE step is the concrete advantage `LWE.advantage` of `mp12Reduction` for a uniform
  secret and errors `(e₀, e_bar)`; the asymptotic `Cslib.Crypto.DecisionLWE` is not invoked.
* Error bounds are infinity norms: `|R| ≤ B_R`, `|e_bar|, |e₀| ≤ B_e`, `|e₁| ≤ B₁`, with
  `4 (B₁ + mbar B_R B_e) < 2 ^ w` and `4 B_e < 2 ^ w` (`MP12Params.Valid`).

## References

* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller*,
  EUROCRYPT 2012][MicciancioPeikert2012], Sections 5 and 6.
* R. Canetti, S. Halevi, J. Katz, *Chosen-Ciphertext Security from Identity-Based Encryption*,
  EUROCRYPT 2004.
-/

@[expose] public section

open scoped NNReal ENNReal Matrix

namespace PaperLib.InformationTheory.Cryptography.LatticeEncryption

/-! ## Full-rank-difference tag encoding -/

section FRD

open Polynomial

/-- The companion matrix of a monic `f` of degree `n` over `ZMod 2`: the matrix of multiplication
by the root of `f` in the power basis of `AdjoinRoot f` (and `0` if the guards fail). -/
noncomputable def companionMod2 (f : (ZMod 2)[X]) (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  if h : f.Monic ∧ f.natDegree = n then
    Matrix.reindex (finCongr h.2) (finCongr h.2)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h.1).basis (AdjoinRoot.root f))
  else 0

/-- The canonical lift `{0, 1} ⊆ ZMod (2 ^ w)` of a bit. -/
def liftMod2 (w : ℕ) (x : ZMod 2) : ZMod (2 ^ w) := (x.val : ZMod (2 ^ w))

/-- The companion matrix of `f`, lifted entrywise to `ZMod (2 ^ w)`. -/
noncomputable def companionLift (w : ℕ) (f : (ZMod 2)[X]) (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  (companionMod2 f n).map (liftMod2 w)

/-- The full-rank-difference encoding of a tag `u ∈ 𝔽₂ⁿ`: `∑ᵢ uᵢ Cᵢ` with `C` the lifted
companion matrix. -/
noncomputable def frdMatrix (w : ℕ) (f : (ZMod 2)[X]) {n : ℕ} (u : Fin n → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  ∑ i : Fin n, liftMod2 w (u i) • companionLift w f n ^ (i : ℕ)

variable {w n : ℕ} {f : (ZMod 2)[X]}

/-- The algebra map `AdjoinRoot f → Mat_n(𝔽₂)` given by the regular representation. -/
noncomputable def companionHom (hf : f.Monic) (hn : f.natDegree = n) :
    AdjoinRoot f →ₐ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
  (Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2) (finCongr hn)).toAlgHom.comp
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis)

/-- The companion matrix is the image of the root under `companionHom`. -/
theorem companionMod2_eq (hf : f.Monic) (hn : f.natDegree = n) :
    companionMod2 f n = companionHom hf hn (AdjoinRoot.root f) := by
  rw [companionMod2, dite_eq_left ⟨hf, hn⟩]
  rfl

/-- The companion matrix is annihilated by `f`. -/
theorem aeval_companionMod2 (hf : f.Monic) (hn : f.natDegree = n) :
    aeval (companionMod2 f n) f = 0 := by
  rw [companionMod2_eq hf hn, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
    map_zero]

/-- The zero tag is encoded by the zero matrix. -/
theorem frdMatrix_zero : frdMatrix w f (0 : Fin n → ZMod 2) = 0 := by
  simp only [frdMatrix, Pi.zero_apply, liftMod2, ZMod.val_zero, Nat.cast_zero, zero_smul,
    Finset.sum_const_zero]

/-- Reducing a lifted bit modulo `2` recovers it. -/
theorem castHom_liftMod2 (hw : 1 ≤ w) (x : ZMod 2) :
    ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2) (liftMod2 w x) = x := by
  simp [liftMod2]

/-- An element of `ZMod (2 ^ w)` is a unit iff its reduction mod `2` is a unit. -/
theorem isUnit_of_isUnit_castHom (hw : 1 ≤ w) (d : ZMod (2 ^ w))
    (hd : IsUnit (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2) d)) : IsUnit d := by
  rw [← ZMod.natCast_zmod_val d] at hd ⊢
  rw [map_natCast] at hd
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by omega)]
  rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff] at hd
  exact hd

/-- Nonzero combinations of powers of the root are nonzero in `AdjoinRoot f`. -/
theorem sum_smul_root_pow_ne_zero (hf : f.Monic) {c : Fin f.natDegree → ZMod 2} (hc : c ≠ 0) :
    ∑ i : Fin f.natDegree, c i • AdjoinRoot.root f ^ (i : ℕ) ≠ 0 := by
  intro h
  apply hc
  have hli := (AdjoinRoot.powerBasis' hf).basis.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  funext i
  refine hli c (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h) i
  rw [(AdjoinRoot.powerBasis' hf).basis_eq_pow]
  rfl

/-- Reducing an FRD encoding modulo `2` gives `∑ᵢ uᵢ Cⁱ` over `𝔽₂`. -/
theorem map_frdMatrix (hw : 1 ≤ w) (u : Fin n → ZMod 2) :
    (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix (frdMatrix w f u) =
      ∑ i : Fin n, u i • companionMod2 f n ^ (i : ℕ) := by
  set φ := ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)
  have hC : φ.mapMatrix (companionLift w f n) = companionMod2 f n := by
    ext i j; simp [companionLift, φ, castHom_liftMod2 hw]
  rw [frdMatrix, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul φ), ← RingHom.mapMatrix_apply,
    map_pow, hC, castHom_liftMod2 hw]

/-- Distinct tags have FRD encodings with invertible difference. -/
theorem frdMatrix_sub_isUnit (hw : 1 ≤ w) (hf : f.Monic) (hirr : Irreducible f)
    (hn : f.natDegree = n) {u v : Fin n → ZMod 2} (huv : u ≠ v) :
    IsUnit (frdMatrix w f u - frdMatrix w f v) := by
  subst hn
  have := Fact.mk hirr
  set φ := ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)
  have himg : φ.mapMatrix (frdMatrix w f u - frdMatrix w f v) =
      companionHom hf rfl (∑ i, (u - v) i • AdjoinRoot.root f ^ (i : ℕ)) := by
    rw [map_sub, map_frdMatrix hw, map_frdMatrix hw, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_pow, ← companionMod2_eq hf rfl, Pi.sub_apply, sub_smul]
  rw [Matrix.isUnit_iff_isUnit_det]
  apply isUnit_of_isUnit_castHom hw
  rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det, himg]
  exact (isUnit_iff_ne_zero.mpr (sum_smul_root_pow_ne_zero hf (sub_ne_zero.mpr huv))).map _

/-- A nonzero tag has an invertible FRD encoding. -/
theorem frdMatrix_isUnit (hw : 1 ≤ w) (hf : f.Monic) (hirr : Irreducible f)
    (hn : f.natDegree = n) {u : Fin n → ZMod 2} (hu : u ≠ 0) : IsUnit (frdMatrix w f u) := by
  simpa [frdMatrix_zero] using frdMatrix_sub_isUnit hw hf hirr hn hu

/-- `X² + X + 1` is monic. -/
theorem monic_X_sq_add_X_add_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
  monicity!

/-- `X² + X + 1` has degree `2`. -/
theorem natDegree_X_sq_add_X_add_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  compute_degree!

/-- `X² + X + 1` is irreducible over `𝔽₂`. -/
theorem irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_X_sq_add_X_add_one]; decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

/-- Concrete instance: `f = X² + X + 1`, `n = 2`, `w = 10`. -/
theorem frdMatrix_sub_isUnit_example : ∀ u v : Fin 2 → ZMod 2, u ≠ v →
    IsUnit (frdMatrix 10 (X ^ 2 + X + 1) u - frdMatrix 10 (X ^ 2 + X + 1) v) :=
  fun _ _ huv => frdMatrix_sub_isUnit (by norm_num) monic_X_sq_add_X_add_one
    irreducible_X_sq_add_X_add_one natDegree_X_sq_add_X_add_one huv

end FRD

/-! ## Interval smudging -/

section Smudging

open Cslib Cslib.Probability MeasureTheory

/-- Uniform integer vector with every coordinate in `[-B, B]`. -/
noncomputable def sampleBox (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ProbComp (ι → ℤ) :=
  (fun x p => ((x p).val : ℤ) - B) <$> ProbComp.uniform (ι → ZMod (2 * B + 1))

/-- Every coordinate of a box sample lies in `[-B, B]`. -/
theorem natAbs_le_of_mem_support_sampleBox {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
    {e : ι → ℤ} (he : e ∈ (ProbComp.eval (sampleBox ι B)).support) (p : ι) :
    (e p).natAbs ≤ B := by
  simp only [sampleBox, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
  obtain ⟨x, -, rfl⟩ := he
  have := ZMod.val_lt (x p)
  dsimp only
  omega

/-- Pushforwards along maps agreeing off `s` are `μ(s)`-close. -/
theorem closeTo_map_of_eq_off {α β : Type*} (μ : PMF α) {f g : α → β} (s : Set α)
    (h : ∀ x ∉ s, f x = g x) : CloseTo (μ.map f) (μ.map g) (μ.toOuterMeasure s) := by
  intro E
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
  by_cases hs : x ∈ s
  · exact Or.inr hs
  · left
    change g x ∈ E
    rw [← h x hs]
    exact hx

/-- Each coordinate of a uniform vector is uniform. -/
theorem uniform_map_eval {ι Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Z] [Nonempty Z]
    (p : ι) :
    (Cslib.Probability.PMF.uniformOfFintype (ι → Z)).map (fun x => x p) =
      Cslib.Probability.PMF.uniformOfFintype Z := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.piSplitAt p fun _ => Z).symm,
    PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  have hc : ∀ a : Z, (Cslib.Probability.PMF.uniformOfFintype ({j // j ≠ p} → Z)).map
      (fun _ => a) = PMF.pure a := fun a => PMF.map_const _ a
  simp [PMF.map_comp, Function.comp_def, Equiv.piSplitAt_symm_apply, hc]

/-- A uniform law gives a set with at most `k` points mass at most `k / |Z|`. -/
theorem toOuterMeasure_uniform_le {Z : Type} [Fintype Z] [Nonempty Z] (S : Set Z)
    [DecidablePred (· ∈ S)] {k : ℕ} (hk : (Finset.univ.filter (· ∈ S)).card ≤ k) :
    (Cslib.Probability.PMF.uniformOfFintype Z).toOuterMeasure S ≤ k / Fintype.card Z := by
  rw [PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_ite,
    Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero, div_eq_mul_inv]
  gcongr

/-- At most `|t|` residues are pushed out of `[0, N)` by a shift of `t`. -/
theorem card_shift_out_le (N : ℕ) [NeZero N] (t : ℤ) :
    (Finset.univ.filter fun a : ZMod N => ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < N)).card
      ≤ t.natAbs := by
  have hinj : Set.InjOn (fun a : ZMod N => (a.val : ℤ)) Set.univ := fun a _ b _ hab =>
    ZMod.val_injective N (Int.natCast_inj.mp hab)
  rcases le_or_gt 0 t with ht | ht
  · calc _ ≤ (Finset.Ico ((N : ℤ) - t) N).card :=
          Finset.card_le_card_of_injOn (fun a => (a.val : ℤ)) ?_ (hinj.mono (by simp))
      _ = t.natAbs := by simp [Int.card_Ico]; omega
    intro a ha
    have := ZMod.val_lt a
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.coe_Ico, Set.mem_Ico] at ha ⊢
    omega
  · calc _ ≤ (Finset.Ico (0 : ℤ) (-t)).card :=
          Finset.card_le_card_of_injOn (fun a => (a.val : ℤ)) ?_ (hinj.mono (by simp))
      _ = t.natAbs := by simp [Int.card_Ico]; omega
    intro a ha
    have := ZMod.val_lt a
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.coe_Ico, Set.mem_Ico] at ha ⊢
    omega

/-- Adding an integer shift to a residue does not wrap when the sum stays in `[0, N)`. -/
theorem val_add_intCast {N : ℕ} [NeZero N] (a : ZMod N) (t : ℤ) (h0 : 0 ≤ (a.val : ℤ) + t)
    (h1 : (a.val : ℤ) + t < N) : ((a + t).val : ℤ) = a.val + t := by
  have : a + (t : ZMod N) = (((a.val : ℤ) + t : ℤ) : ZMod N) := by push_cast; simp
  rw [this, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

/-- Smudging: shifting a box sample of radius `B` by `t` with `‖t‖∞ ≤ T` moves it statistical
distance at most `|ι| T / (2B + 1)`. -/
theorem smudging_closeTo {ι : Type} [Fintype ι] [DecidableEq ι] (B : ℕ) (t : ι → ℤ) {T : ℕ}
    (ht : ∀ p, (t p).natAbs ≤ T) :
    CloseTo ((ProbComp.eval (sampleBox ι B)).map (· + t)) (ProbComp.eval (sampleBox ι B))
      (((Fintype.card ι * T : ℕ) : ℝ≥0) / (2 * B + 1) : ℝ≥0) := by
  set N := 2 * B + 1 with hN
  set μ := Cslib.Probability.PMF.uniformOfFintype (ι → ZMod N)
  let c : (ι → ZMod N) → ι → ℤ := fun x p => ((x p).val : ℤ) - B
  let tZ : ι → ZMod N := fun p => (t p : ZMod N)
  have hμ : μ.map (· + tZ) = μ :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight tZ)
  have hbox : ProbComp.eval (sampleBox ι B) = μ.map c := by
    simp only [sampleBox, ProbComp.eval_map, ProbComp.eval_uniform]; rfl
  let bad : Set (ι → ZMod N) := ⋃ p, (fun x => x p) ⁻¹'
    {a | ¬ (0 ≤ (a.val : ℤ) + t p ∧ (a.val : ℤ) + t p < N)}
  have key : CloseTo (μ.map ((· + t) ∘ c)) (μ.map (c ∘ (· + tZ))) (μ.toOuterMeasure bad) := by
    refine closeTo_map_of_eq_off μ bad fun x hx => funext fun p => ?_
    simp only [bad, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists,
      not_not] at hx
    simp only [Function.comp_apply, Pi.add_apply, c, tZ, val_add_intCast _ _ (hx p).1 (hx p).2]
    ring
  have hbad : μ.toOuterMeasure bad ≤ ∑ _p : ι, (T : ℝ≥0∞) / N := by
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [← PMF.toOuterMeasure_map_apply, uniform_map_eval]
    classical
    exact (toOuterMeasure_uniform_le _ ((card_shift_out_le N (t p)).trans (ht p))).trans_eq
      (by rw [ZMod.card])
  have h2 : μ.map c = μ.map (c ∘ (· + tZ)) := by rw [← PMF.map_comp, hμ]
  rw [hbox, PMF.map_comp, h2]
  refine key.mono (hbad.trans_eq ?_)
  rw [ENNReal.coe_div (by positivity)]
  simp [Finset.sum_const, hN, mul_div_assoc]

/-- The symmetric direction of `smudging_closeTo`. -/
theorem smudging_closeTo_symm {ι : Type} [Fintype ι] [DecidableEq ι] (B : ℕ) (t : ι → ℤ)
    {T : ℕ} (ht : ∀ p, (t p).natAbs ≤ T) :
    CloseTo (ProbComp.eval (sampleBox ι B)) ((ProbComp.eval (sampleBox ι B)).map (· + t))
      (((Fintype.card ι * T : ℕ) : ℝ≥0) / (2 * B + 1) : ℝ≥0) :=
  (smudging_closeTo B t ht).symm

end Smudging

/-! ## Tag-based encryption, selective-tag CCA, and the CHK transform -/

section Generic

open Cslib Cslib.Crypto

/-- A tag-based public-key encryption scheme for one-bit messages. -/
structure TagPKE where
  /-- Public keys. -/
  PK : Type
  /-- Secret keys. -/
  SK : Type
  /-- Tags. -/
  Tag : Type
  /-- Ciphertext bodies (the tag is transmitted separately). -/
  Ct : Type
  /-- Key generation. -/
  keyGen : ProbComp (PK × SK)
  /-- Encryption of a bit under a tag. -/
  encrypt : PK → Tag → Bool → ProbComp Ct
  /-- Deterministic decryption under a tag. -/
  decrypt : SK → PK → Tag → Ct → Option Bool

namespace TagPKE

variable (S : TagPKE)

open Classical in
/-- The decryption oracle of the selective-tag game: it refuses the committed tag. -/
noncomputable def restrictedDec (sk : S.SK) (pk : S.PK) (tag : S.Tag) :
    S.Tag → S.Ct → Option Bool :=
  fun u ct => if u = tag then none else S.decrypt sk pk u ct

/-- A selective-tag (weak) chosen-ciphertext adversary: it commits to the challenge tag before
seeing the public key, and receives the tag-restricted decryption oracle in both phases. -/
structure SelTagAdversary where
  /-- Adversary state. -/
  St : Type
  /-- Commit to the challenge tag. -/
  commit : ProbComp (S.Tag × St)
  /-- First phase, with the public key and the restricted decryption oracle. -/
  attack : St → S.PK → (S.Tag → S.Ct → Option Bool) → ProbComp St
  /-- Second phase: guess the bit from the challenge, still with the restricted oracle. -/
  guess : St → S.Ct → (S.Tag → S.Ct → Option Bool) → ProbComp Bool

/-- The selective-tag CCA experiment: outputs whether the adversary guessed the hidden bit. -/
noncomputable def selTagGame (A : S.SelTagAdversary) : Experiment := do
  let c ← A.commit
  let k ← S.keyGen
  let st ← A.attack c.2 k.1 (S.restrictedDec k.2 k.1 c.1)
  let μ ← ProbComp.uniform Bool
  let ct ← S.encrypt k.1 c.1 μ
  let μ' ← A.guess st ct (S.restrictedDec k.2 k.1 c.1)
  return (μ' == μ)

/-- Selective-tag CCA advantage: distance of the success probability from `1/2`. -/
noncomputable def selTagAdvantage (A : S.SelTagAdversary) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (S.selTagGame A))

end TagPKE

/-! ## The Canetti–Halevi–Katz transform (MP12 §6.2) -/

/-- A one-time signature scheme on messages of type `Msg`. -/
structure StrongOTS (Msg : Type) where
  /-- Verification keys. -/ VK : Type
  /-- Signing keys. -/ SK : Type
  /-- Signatures. -/ Sig : Type
  /-- Key generation. -/ gen : ProbComp (VK × SK)
  /-- Signing. -/ sign : SK → Msg → ProbComp Sig
  /-- Deterministic verification. -/ verify : VK → Msg → Sig → Bool

namespace StrongOTS

variable {Msg : Type} (OTS : StrongOTS Msg)

/-- A strong one-time forger: it sees the verification key, asks for one signature, and must
output a valid message–signature pair different from the one it received. -/
structure SEUF1Forger where
  /-- Forger state. -/ St : Type
  /-- Choose the message to be signed. -/ choose : OTS.VK → ProbComp (Msg × St)
  /-- Output a forgery. -/ forge : St → OTS.Sig → ProbComp (Msg × OTS.Sig)

open Classical in
/-- The strong one-time unforgeability experiment. -/
noncomputable def sEUF1Game (F : OTS.SEUF1Forger) : Experiment := do
  let k ← OTS.gen
  let m ← F.choose k.1
  let σ ← OTS.sign k.2 m.1
  let f ← F.forge m.2 σ
  return (OTS.verify k.1 f.1 f.2 && decide (f ≠ (m.1, σ)))

/-- The strong one-time forging advantage. -/
noncomputable def sEUF1Adv (F : OTS.SEUF1Forger) : ℝ≥0 :=
  Experiment.succProbability (OTS.sEUF1Game F)

end StrongOTS

/-- The difference lemma for two laws agreeing off a `bad` event. -/
theorem pmf_untilBad {α : Type} (p q : PMF α) (bad : α → Bool)
    (hpq : ∀ x, bad x = false → p x = q x) (g : α → PMF Bool) :
    p.bind g true ≤ q.bind g true + (q.bind fun x => PMF.pure (bad x)) true ∧
      q.bind g true ≤ p.bind g true + (q.bind fun x => PMF.pure (bad x)) true := by
  have hle : ∀ p q : PMF α, (∀ x, bad x = false → p x = q x) →
      p.bind g true ≤ q.bind g true + (p.bind fun x => PMF.pure (bad x)) true := by
    intro p q hpq
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    cases h : bad x
    · simp [hpq x h]
    · simpa [h] using le_add_left (mul_le_of_le_one_right zero_le (PMF.coe_le_one (g x) true))
  have hb : ∀ r : PMF α,
      (r.bind fun x => PMF.pure (bad x)) true = ∑' x, if bad x = true then r x else 0 :=
    fun r => by rw [PMF.bind_apply]; exact tsum_congr fun x => by cases bad x <;> simp
  have split : ∀ r : PMF α, (∑' x, if bad x = true then r x else 0) +
      ∑' x, (if bad x = true then 0 else r x) = 1 := fun r => by
    rw [← tsum_add, ← r.tsum_coe]; exact tsum_congr fun x => by split_ifs <;> simp
  have hgood : (∑' x, if bad x = true then 0 else p x) = ∑' x, if bad x = true then 0 else q x :=
    tsum_congr fun x => by by_cases h : bad x = true <;> simp [h, hpq x]
  have hne : (∑' x, if bad x = true then 0 else q x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (split q ▸ le_add_self)
  have hmass : (p.bind fun x => PMF.pure (bad x)) true = (q.bind fun x => PMF.pure (bad x)) true
    := by rw [hb, hb]; exact (ENNReal.add_left_inj hne).1 ((hgood ▸ split p).trans (split q).symm)
  exact ⟨(hle p q hpq).trans_eq (by rw [hmass]), hle q p fun x hx => (hpq x hx).symm⟩

/-- An adaptive chosen-ciphertext adversary against a bit-encryption scheme with public keys `PK`
and ciphertexts `C`. The CCA2 game delivers the challenge first (`init`); the adversary then makes
`numQueries` adaptive decryption queries, all after the challenge (`query`/`answer`), and
guesses. -/
structure CCA2Adversary (PK C : Type) where
  /-- Adversary state. -/ St : Type
  /-- Receive the public key and the challenge ciphertext. -/ init : PK → C → ProbComp St
  /-- Produce the next decryption query. -/ query : St → ProbComp (C × St)
  /-- Absorb the oracle's answer. -/ answer : St → Option Bool → St
  /-- Guess the hidden bit. -/ guess : St → ProbComp Bool
  /-- Number of decryption queries. -/ numQueries : ℕ

namespace CCA2Adversary

variable {PK C : Type} (A : CCA2Adversary PK C)

/-- Run `k` adaptive queries against the oracle `O`, returning the final state and the log of
queries (most recent first). -/
def runQueries (O : C → Option Bool) : ℕ → A.St → List C → ProbComp (A.St × List C)
  | 0, st, log => pure (st, log)
  | k + 1, st, log => do
    let r ← A.query st
    runQueries O k (A.answer r.2 (O r.1)) (r.1 :: log)

/-- Every query already in the log stays in the final log. -/
theorem mem_log_of_mem_support (O : C → Option Bool) : ∀ (k : ℕ) (st : A.St) (log : List C)
    (x : A.St × List C), x ∈ (ProbComp.eval (A.runQueries O k st log)).support →
      ∀ c ∈ log, c ∈ x.2
  | 0, st, log, x, hx, c, hc => by
    simp only [runQueries, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hx
    exact hx ▸ hc
  | k + 1, st, log, x, hx, c, hc => by
    simp only [runQueries, ProbComp.eval_bind, PMF.support_bind, Set.mem_iUnion] at hx
    obtain ⟨r, -, hr⟩ := hx
    exact mem_log_of_mem_support O k _ _ x hr c (List.mem_cons_of_mem _ hc)

/-- Oracles that agree off the `bad` queries give the same law on runs with no bad query. -/
theorem eval_runQueries_eq (O O' : C → Option Bool) (bad : C → Bool)
    (h : ∀ c, bad c = false → O c = O' c) : ∀ (k : ℕ) (st : A.St) (log : List C)
    (x : A.St × List C), x.2.any bad = false →
      ProbComp.eval (A.runQueries O k st log) x = ProbComp.eval (A.runQueries O' k st log) x
  | 0, st, log, x, _ => rfl
  | k + 1, st, log, x, hx => by
    simp only [runQueries, ProbComp.eval_bind, PMF.bind_apply]
    refine tsum_congr fun r => ?_
    cases hb : bad r.1
    · rw [h _ hb, eval_runQueries_eq O O' bad h k _ _ x hx]
    · have h0 : ∀ O'' : C → Option Bool,
          ProbComp.eval (A.runQueries O'' k (A.answer r.2 (O'' r.1)) (r.1 :: log)) x = 0 :=
        fun O'' => (PMF.apply_eq_zero_iff _ _).2 fun hm => by
          have := mem_log_of_mem_support A O'' k _ _ x hm r.1 List.mem_cons_self
          simp only [List.any_eq_false] at hx
          exact hx _ this hb
      rw [h0 O, h0 O']

/-- The difference lemma for `runQueries` with oracles agreeing off `bad` queries. -/
theorem runQueries_untilBad (O O' : C → Option Bool) (bad : C → Bool)
    (h : ∀ c, bad c = false → O c = O' c) (k : ℕ) (st : A.St) (log : List C)
    (g : A.St × List C → PMF Bool) :
    let p := ProbComp.eval (A.runQueries O k st log)
    let q := ProbComp.eval (A.runQueries O' k st log)
    p.bind g true ≤ q.bind g true + (q.bind fun r => PMF.pure (r.2.any bad)) true ∧
      q.bind g true ≤ p.bind g true + (q.bind fun r => PMF.pure (r.2.any bad)) true :=
  pmf_untilBad _ _ _ (eval_runQueries_eq A O O' bad h k st log) g

end CCA2Adversary

namespace TagPKE

variable (S : TagPKE) {OTS : StrongOTS S.Ct} (encodeVK : OTS.VK → S.Tag)

/-- CHK encryption: sample a one-time key pair, encrypt under the tag `encodeVK vk` and sign the
ciphertext body. -/
noncomputable def cca2Encrypt (pk : S.PK) (μ : Bool) : ProbComp (OTS.VK × S.Ct × OTS.Sig) := do
  let k ← OTS.gen
  let ct ← S.encrypt pk (encodeVK k.1) μ
  let σ ← OTS.sign k.2 ct
  return (k.1, ct, σ)

/-- CHK decryption: reject invalid signatures, otherwise decrypt under the tag `encodeVK vk`. -/
def cca2Decrypt (sk : S.SK) (pk : S.PK) (c : OTS.VK × S.Ct × OTS.Sig) : Option Bool :=
  if OTS.verify c.1 c.2.1 c.2.2 then S.decrypt sk pk (encodeVK c.1) c.2.1 else none

open Classical in
/-- The IND-CCA2 experiment for the CHK scheme. The challenge is delivered first, then the
adversary makes `numQueries` adaptive post-challenge queries to a decryption oracle that refuses
only the challenge itself. -/
noncomputable def cca2Game (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) : Experiment := do
  let k ← S.keyGen
  let μ ← ProbComp.uniform Bool
  let c ← S.cca2Encrypt encodeVK k.1 μ
  let st ← A.init k.1 c
  let r ← A.runQueries (fun c' => if c' = c then none else S.cca2Decrypt encodeVK k.2 k.1 c')
    A.numQueries st []
  let μ' ← A.guess r.1
  return (μ' == μ)

/-- IND-CCA2 advantage of the CHK scheme. -/
noncomputable def cca2Advantage (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (S.cca2Game encodeVK A))

open Classical in
/-- The CCA2 oracle simulated from a tag-restricted oracle `O`: refuse the challenge verification
key `vk`, reject invalid signatures, and otherwise forward to `O` under the tag `encodeVK`. -/
noncomputable def simOracle (vk : OTS.VK) (O : S.Tag → S.Ct → Option Bool)
    (c : OTS.VK × S.Ct × OTS.Sig) : Option Bool :=
  if c.1 = vk then none else if OTS.verify c.1 c.2.1 c.2.2 then O (encodeVK c.1) c.2.1 else none

/-- The selective-tag adversary built from a CCA2 adversary: it commits to `encodeVK vk*` for a
fresh one-time key pair, records `pk`, and in the guess phase signs the challenge body and runs
the CCA2 adversary against `simOracle`. -/
noncomputable def cca2ToSelTag (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    S.SelTagAdversary where
  St := (OTS.VK × OTS.SK) × Option S.PK
  commit := do
    let k ← OTS.gen
    return (encodeVK k.1, (k, none))
  attack st pk _ := return (st.1, some pk)
  guess st ct O := match st.2 with
    | none => return false
    | some pk => do
      let σ ← OTS.sign st.1.2 ct
      let s ← A.init pk (st.1.1, ct, σ)
      let r ← A.runQueries (S.simOracle encodeVK st.1.1 O) A.numQueries s []
      A.guess r.1

open Classical in
/-- A query is *bad* for the challenge `c` if it reuses the challenge verification key with a
valid signature without being the challenge. -/
noncomputable def IsBad (c c' : OTS.VK × S.Ct × OTS.Sig) : Bool :=
  decide (c'.1 = c.1 ∧ OTS.verify c'.1 c'.2.1 c'.2.2 = true ∧ c' ≠ c)

/-- The first bad query of a log, as a message–signature pair (the challenge pair if none). -/
noncomputable def firstBad (c : OTS.VK × S.Ct × OTS.Sig) (log : List (OTS.VK × S.Ct × OTS.Sig)) :
    S.Ct × OTS.Sig :=
  match log.find? (S.IsBad c) with
  | some c' => (c'.2.1, c'.2.2)
  | none => (c.2.1, c.2.2)

/-- The forger built from a CCA2 adversary: it generates the PKE keys, encrypts a random bit under
`encodeVK vk*`, asks for a signature on the ciphertext body, runs the adversary against the
oracle refusing `vk*`, and outputs the first bad query (or the challenge pair if none). -/
noncomputable def cca2ToForger (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    OTS.SEUF1Forger where
  St := (S.PK × S.SK) × OTS.VK × S.Ct
  choose vk := do
    let k ← S.keyGen
    let μ ← ProbComp.uniform Bool
    let ct ← S.encrypt k.1 (encodeVK vk) μ
    return (ct, (k, vk, ct))
  forge st σ := do
    let c := (st.2.1, st.2.2, σ)
    let s ← A.init st.1.1 c
    let r ← A.runQueries (S.simOracle encodeVK st.2.1 (S.decrypt st.1.2 st.1.1))
      A.numQueries s []
    return S.firstBad c r.2

open Classical in
/-- Hybrid `G1`: the CCA2 game whose oracle refuses every query carrying the challenge
verification key. -/
noncomputable def cca2Game1 (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    Experiment := do
  let k ← S.keyGen
  let μ ← ProbComp.uniform Bool
  let c ← S.cca2Encrypt encodeVK k.1 μ
  let st ← A.init k.1 c
  let r ← A.runQueries (S.simOracle encodeVK c.1 (S.decrypt k.2 k.1)) A.numQueries st []
  let μ' ← A.guess r.1
  return (μ' == μ)

/-- The bad event of `G1`: its run logs a bad query. -/
noncomputable def cca2BadGame (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    Experiment := do
  let k ← S.keyGen
  let μ ← ProbComp.uniform Bool
  let c ← S.cca2Encrypt encodeVK k.1 μ
  let st ← A.init k.1 c
  let r ← A.runQueries (S.simOracle encodeVK c.1 (S.decrypt k.2 k.1)) A.numQueries st []
  return r.2.any (S.IsBad c)

open Classical in
/-- The real and the `vk*`-refusing oracles agree on every query that is not bad. -/
theorem oracle_eq_of_not_isBad (sk : S.SK) (pk : S.PK) (c c' : OTS.VK × S.Ct × OTS.Sig)
    (h : S.IsBad c c' = false) :
    (if c' = c then none else S.cca2Decrypt encodeVK sk pk c') =
      S.simOracle encodeVK c.1 (S.decrypt sk pk) c' := by
  simp only [IsBad, decide_eq_false_iff_not, not_and, not_not] at h
  unfold simOracle cca2Decrypt
  by_cases h1 : c' = c
  · simp [h1]
  · by_cases h2 : c'.1 = c.1
    · have h3 : OTS.verify c.1 c'.2.1 c'.2.2 = false := by
        rw [← h2]; by_contra h3; exact h1 (h h2 (by simpa using h3))
      simp [h1, h2, h3]
    · simp [h1, h2]

/-- Hop `G0 → G1`: identical until a bad query is logged. -/
theorem advantage_game_game1_le (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    Game.advantage (ProbComp.eval (S.cca2Game encodeVK A)) (ProbComp.eval (S.cca2Game1 encodeVK A))
      ≤ Experiment.succProbability (S.cca2BadGame encodeVK A) := by
  have hpt : (ProbComp.eval (S.cca2Game encodeVK A)) true ≤
        (ProbComp.eval (S.cca2Game1 encodeVK A)) true +
          (ProbComp.eval (S.cca2BadGame encodeVK A)) true ∧
      (ProbComp.eval (S.cca2Game1 encodeVK A)) true ≤
        (ProbComp.eval (S.cca2Game encodeVK A)) true +
          (ProbComp.eval (S.cca2BadGame encodeVK A)) true := by
    simp only [cca2Game, cca2Game1, cca2BadGame, ProbComp.eval_bind, ProbComp.eval_pure]
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun k => ?_
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun μ => ?_
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun c => ?_
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun st => ?_
    exact A.runQueries_untilBad _ _ (S.IsBad c) (S.oracle_eq_of_not_isBad encodeVK k.2 k.1 c)
      _ st [] _
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ _) hpt.1 hpt.2
  exact NNReal.coe_le_coe.mp (by simpa only [Game.coe_succProbability] using hadv)

open Classical in
/-- The forger's output wins exactly when the log contains a bad query. -/
theorem firstBad_wins (vk : OTS.VK) (ct : S.Ct) (σ : OTS.Sig)
    (log : List (OTS.VK × S.Ct × OTS.Sig)) :
    (OTS.verify vk (S.firstBad (vk, ct, σ) log).1 (S.firstBad (vk, ct, σ) log).2 &&
      decide (S.firstBad (vk, ct, σ) log ≠ (ct, σ))) = log.any (S.IsBad (vk, ct, σ)) := by
  unfold firstBad
  cases h : log.find? (S.IsBad (vk, ct, σ)) with
  | none =>
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false]
    exact (List.any_eq_false.2 fun x hx => by simpa using List.find?_eq_none.1 h x hx).symm
  | some c' =>
    have hb := List.find?_some h
    rw [List.any_eq_true.2 ⟨c', List.mem_of_find?_eq_some h, hb⟩]
    simp only [IsBad, decide_eq_true_eq] at hb
    obtain ⟨h1, h2, h3⟩ := hb
    obtain ⟨v, m, σ⟩ := c'
    simp only at h1 h2 h3 ⊢
    subst h1
    simpa [h2, imp_iff_not_or] using h3

/-- The bad event of `G1` is the strong one-time forging experiment of `cca2ToForger`. -/
theorem eval_cca2BadGame (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    ProbComp.eval (S.cca2BadGame encodeVK A) =
      ProbComp.eval (OTS.sEUF1Game (S.cca2ToForger encodeVK A)) := by
  simp only [cca2BadGame, StrongOTS.sEUF1Game, cca2ToForger, cca2Encrypt, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, S.firstBad_wins]
  simp only [PMF.bind_comm (ProbComp.uniform Bool).eval OTS.gen.eval]
  rw [PMF.bind_comm S.keyGen.eval OTS.gen.eval]

/-- The simulated oracle built on the tag-restricted oracle is the `vk*`-refusing oracle, since
`encodeVK` is injective. -/
theorem simOracle_restrictedDec (henc : Function.Injective encodeVK) (sk : S.SK) (pk : S.PK)
    (vk : OTS.VK) :
    S.simOracle encodeVK vk (S.restrictedDec sk pk (encodeVK vk)) =
      S.simOracle encodeVK vk (S.decrypt sk pk) := by
  funext c
  unfold simOracle restrictedDec
  by_cases h : c.1 = vk <;> simp [h, henc.eq_iff]

/-- `G1` is the selective-tag game of `cca2ToSelTag` (by injectivity of `encodeVK`). -/
theorem eval_cca2Game1 (henc : Function.Injective encodeVK)
    (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    ProbComp.eval (S.cca2Game1 encodeVK A) =
      ProbComp.eval (S.selTagGame (S.cca2ToSelTag encodeVK A)) := by
  simp only [cca2Game1, selTagGame, cca2ToSelTag, cca2Encrypt, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, S.simOracle_restrictedDec encodeVK henc]
  simp only [PMF.bind_comm (ProbComp.uniform Bool).eval OTS.gen.eval]
  rw [PMF.bind_comm S.keyGen.eval OTS.gen.eval]

/-- **CHK / MP12 §6.2.** Selective-tag CCA security plus a strong one-time signature give IND-CCA2
security: the CCA2 advantage is at most the selective-tag advantage of `cca2ToSelTag` plus the
strong one-time forging advantage of `cca2ToForger`. In the CCA2 game the challenge is delivered
first and all `numQueries` decryption queries are adaptive post-challenge queries. -/
theorem cca2_of_selTag_and_strongOTS (henc : Function.Injective encodeVK)
    (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    S.cca2Advantage encodeVK A ≤
      S.selTagAdvantage (S.cca2ToSelTag encodeVK A) +
        OTS.sEUF1Adv (S.cca2ToForger encodeVK A) := by
  have h1 := S.advantage_game_game1_le encodeVK A
  rw [Experiment.succProbability, S.eval_cca2BadGame] at h1
  unfold cca2Advantage selTagAdvantage
  rw [← S.eval_cca2Game1 encodeVK henc]
  exact (Game.advantage_triangle _ (ProbComp.eval (S.cca2Game1 encodeVK A)) _).trans
    ((add_le_add h1 le_rfl).trans_eq (add_comm _ _))

end TagPKE

end Generic

section MP12

open Cslib Cslib.Crypto Cslib.Crypto.LWE.Trapdoor Polynomial

/-! ### The MP12 tag-based scheme -/

variable {n mbar w : ℕ}

/-- An MP12 public key: the matrix `A = [Abar | A₁]` and the vector `u` used to carry the
message bit. -/
structure PublicKey (n mbar w : ℕ) where
  /-- The parity-check matrix `[Abar | -Abar R]` (tag `0`). -/
  A : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))
  /-- The message-carrying vector. -/
  uvec : Fin n → ZMod (2 ^ w)

/-- An MP12 ciphertext body `(b, c)`; the tag is transmitted separately. -/
abbrev CtBody (n mbar w : ℕ) : Type :=
  (Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)) × ZMod (2 ^ w)

/-- Parameters of the MP12 scheme: the FRD modulus polynomial, the error bounds `B_e`, `B₁`, and
samplers for the trapdoor `R`, the error `e_bar` and the message error `e₀`. -/
structure MP12Params (n mbar w : ℕ) where
  /-- The polynomial defining the FRD tag encoding. -/
  f : (ZMod 2)[X]
  /-- Bound on `e_bar` and `e₀`. -/
  Be : ℕ
  /-- Smudging bound on `e₁`. -/
  B1 : ℕ
  /-- Trapdoor sampler. -/
  trapS : ProbComp (Matrix (Fin mbar) (Fin n × Fin w) ℤ)
  /-- Sampler for `e_bar`. -/
  ebarS : ProbComp (Fin mbar → ℤ)
  /-- Sampler for `e₀`. -/
  e0S : ProbComp ℤ

/-- The tag-`u` matrix `A_u = [Abar | A₁ + H_u G]` computed from the public key alone. -/
noncomputable def tagMatrix (f : (ZMod 2)[X]) (pk : PublicKey n mbar w) (u : Fin n → ZMod 2) :
    Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) :=
  Matrix.fromCols pk.A.toCols₁ (pk.A.toCols₂ + frdMatrix w f u * gadgetMatrix w)

theorem tagMatrix_taggedMatrix (f : (ZMod 2)[X]) (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (H : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (uvec : Fin n → ZMod (2 ^ w)) (u : Fin n → ZMod 2) :
    tagMatrix f ⟨taggedMatrix w Abar R H, uvec⟩ u =
      taggedMatrix w Abar R (H + frdMatrix w f u) := by
  simp only [tagMatrix, taggedMatrix, Matrix.toCols₁_fromCols, Matrix.toCols₂_fromCols,
    taggedRightBlock, Matrix.add_mul]
  congr 1
  abel

/-- Deterministic core of encryption. -/
noncomputable def encryptCore (f : (ZMod 2)[X]) (pk : PublicKey n mbar w) (u : Fin n → ZMod 2)
    (μ : Bool) (s : Fin n → ZMod (2 ^ w)) (ebar : Fin mbar → ℤ) (e1 : Fin n × Fin w → ℤ) (e0 : ℤ) :
    CtBody n mbar w :=
  (trapdoorLWE w (tagMatrix f pk u) s (Sum.elim ebar e1),
    s ⬝ᵥ pk.uvec + (e0 : ZMod (2 ^ w)) + LWE.encodeBit w μ)

/-- MP12 key generation. -/
noncomputable def mp12KeyGen (P : MP12Params n mbar w) :
    ProbComp (PublicKey n mbar w × Matrix (Fin mbar) (Fin n × Fin w) ℤ) := do
  let Abar ← ProbComp.uniform (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
  let R ← P.trapS
  let uvec ← ProbComp.uniform (Fin n → ZMod (2 ^ w))
  return (⟨taggedMatrix w Abar R 0, uvec⟩, R)

/-- The uniform LWE secret sampler (kept opaque to separate it from key-generation coins). -/
noncomputable def sampleSecret (n w : ℕ) : ProbComp (Fin n → ZMod (2 ^ w)) :=
  ProbComp.uniform (Fin n → ZMod (2 ^ w))

/-- MP12 encryption. -/
noncomputable def mp12Encrypt (P : MP12Params n mbar w) (pk : PublicKey n mbar w)
    (u : Fin n → ZMod 2) (μ : Bool) : ProbComp (CtBody n mbar w) := do
  let s ← sampleSecret n w
  let ebar ← P.ebarS
  let e1 ← sampleBox (Fin n × Fin w) P.B1
  let e0 ← P.e0S
  return encryptCore P.f pk u μ s ebar e1 e0

/-- Shortness test applied by decryption. -/
def IsShortErr (Be B1 : ℕ) (e : Fin mbar ⊕ (Fin n × Fin w) → ℤ) : Prop :=
  (∀ j, (e (Sum.inl j)).natAbs ≤ Be) ∧ ∀ p, (e (Sum.inr p)).natAbs ≤ B1

/-- Admissible MP12 parameters: FRD guards, support bounds of the samplers, and the
correctness/inversion margins. -/
structure MP12Params.Valid (P : MP12Params n mbar w) (BR : ℕ) : Prop where
  /-- The modulus is at least `2`. -/
  hw : 1 ≤ w
  /-- `f` is monic. -/
  monic : P.f.Monic
  /-- `f` is irreducible over `𝔽₂`. -/
  irreducible : Irreducible P.f
  /-- `f` has degree `n`. -/
  natDegree : P.f.natDegree = n
  /-- Trapdoor entries are bounded by `B_R`. -/
  trap_le : ∀ R ∈ (ProbComp.eval P.trapS).support, ∀ j p, (R j p).natAbs ≤ BR
  /-- `e_bar` is bounded by `B_e`. -/
  ebar_le : ∀ e ∈ (ProbComp.eval P.ebarS).support, ∀ j, (e j).natAbs ≤ P.Be
  /-- `e₀` is bounded by `B_e`. -/
  e0_le : ∀ e ∈ (ProbComp.eval P.e0S).support, e.natAbs ≤ P.Be
  /-- Inversion margin for the projected error. -/
  margin : 4 * (P.B1 + mbar * BR * P.Be) < 2 ^ w
  /-- Decoding margin. -/
  margin_e : 4 * P.Be < 2 ^ w

open Classical in
/-- Trapdoor decryption with tag offset `H₀`. -/
noncomputable def mp12DecryptWith (P : MP12Params n mbar w)
    (H₀ : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (pk : PublicKey n mbar w) (u : Fin n → ZMod 2) (ct : CtBody n mbar w) : Option Bool :=
  if u = 0 then none else
    let H := H₀ + frdMatrix w P.f u
    let se := invertLWE w pk.A.toCols₁ R H H⁻¹ ct.1
    if ct.1 = trapdoorLWE w (tagMatrix P.f pk u) se.1 se.2 ∧ IsShortErr P.Be P.B1 se.2 then
      some (LWE.decode w (ct.2 - se.1 ⬝ᵥ pk.uvec))
    else none

/-- MP12 decryption with the real secret key. -/
noncomputable def mp12Decrypt (P : MP12Params n mbar w) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (pk : PublicKey n mbar w) (u : Fin n → ZMod 2) (ct : CtBody n mbar w) : Option Bool :=
  mp12DecryptWith P 0 R pk u ct

open Classical in
/-- Ideal decryption from the public key alone. -/
noncomputable def mp12IdealDecrypt (P : MP12Params n mbar w) (pk : PublicKey n mbar w)
    (u : Fin n → ZMod 2) (ct : CtBody n mbar w) : Option Bool :=
  if u = 0 then none else
    if h : ∃ se : (Fin n → ZMod (2 ^ w)) × (Fin mbar ⊕ (Fin n × Fin w) → ℤ),
        IsShortErr P.Be P.B1 se.2 ∧ ct.1 = trapdoorLWE w (tagMatrix P.f pk u) se.1 se.2 then
      some (LWE.decode w (ct.2 - (Classical.choose h).1 ⬝ᵥ pk.uvec))
    else none

/-- Projected-error bound. -/
theorem natAbs_projectedError_le_of_short {Be B1 BR : ℕ} (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (hR : ∀ j p, (R j p).natAbs ≤ BR) {e : Fin mbar ⊕ (Fin n × Fin w) → ℤ}
    (he : IsShortErr Be B1 e) (p : Fin n × Fin w) :
    (projectedError R e p).natAbs ≤ mbar * BR * Be + B1 := by
  simp only [projectedError, Pi.add_apply, Matrix.vecMul, dotProduct, Function.comp_apply]
  calc _ ≤ (∑ j, e (Sum.inl j) * R j p).natAbs + (e (Sum.inr p)).natAbs := Int.natAbs_add_le _ _
    _ ≤ ∑ j, (e (Sum.inl j) * R j p).natAbs + B1 :=
      add_le_add (Int.natAbs_sum_le _ _) (he.2 p)
    _ ≤ ∑ _j : Fin mbar, Be * BR + B1 := by
      gcongr with j
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (he.1 j) (hR j p)
    _ = _ := by simp; ring

/-- Trapdoor inversion recovers every short `(s, e)`. -/
theorem invertLWE_of_short {Be B1 BR : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (hR : ∀ j p, (R j p).natAbs ≤ BR)
    (hb : 4 * (B1 + mbar * BR * Be) < 2 ^ w) (hBe : 4 * Be < 2 ^ w)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (s : Fin n → ZMod (2 ^ w)) {e : Fin mbar ⊕ (Fin n × Fin w) → ℤ} (he : IsShortErr Be B1 e) :
    invertLWE w Abar R H Hinv (trapdoorLWE w (taggedMatrix w Abar R H) s e) = (s, e) := by
  refine invertLWE_trapdoorLWE w Abar R hH s e (fun p => ?_) (fun k => ?_)
  · have := natAbs_projectedError_le_of_short R hR he p
    omega
  · rcases k with j | p
    · have := he.1 j; omega
    · have := he.2 p; omega

/-- The left block of a tagged matrix is `Abar`. -/
theorem toCols₁_taggedMatrix (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (H : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    (taggedMatrix w Abar R H).toCols₁ = Abar :=
  Matrix.toCols₁_fromCols _ _

/-- Trapdoor decryption agrees with ideal decryption whenever the effective tag is invertible. -/
theorem mp12DecryptWith_eq_ideal (P : MP12Params n mbar w) {BR : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (H₀ : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) (uvec : Fin n → ZMod (2 ^ w))
    (hR : ∀ j p, (R j p).natAbs ≤ BR) (hb : 4 * (P.B1 + mbar * BR * P.Be) < 2 ^ w)
    (hBe : 4 * P.Be < 2 ^ w) (u : Fin n → ZMod 2) (hu : u ≠ 0 → IsUnit (H₀ + frdMatrix w P.f u))
    (ct : CtBody n mbar w) :
    mp12DecryptWith P H₀ R ⟨taggedMatrix w Abar R H₀, uvec⟩ u ct =
      mp12IdealDecrypt P ⟨taggedMatrix w Abar R H₀, uvec⟩ u ct := by
  unfold mp12DecryptWith mp12IdealDecrypt
  by_cases hu0 : u = 0
  · simp [hu0]
  have hH : (H₀ + frdMatrix w P.f u) * (H₀ + frdMatrix w P.f u)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hu hu0))
  have hinv := fun s e (he : IsShortErr P.Be P.B1 e) => invertLWE_of_short Abar R hR hb hBe hH s he
  simp only [hu0, ite_false]
  split_ifs with hv h h
  · obtain ⟨hcs, hce⟩ := Classical.choose_spec h
    generalize Classical.choose h = se at hcs hce ⊢
    simp only [toCols₁_taggedMatrix, tagMatrix_taggedMatrix] at hce ⊢
    have h1 := hinv se.1 se.2 hcs
    rw [← hce] at h1
    rw [h1]
  · obtain ⟨heq, hs⟩ := hv
    exact absurd ⟨_, hs, heq⟩ h
  · obtain ⟨⟨s, e⟩, hs, hct⟩ := h
    simp only [toCols₁_taggedMatrix, tagMatrix_taggedMatrix] at hv hct
    rw [hct, hinv s e hs] at hv
    exact absurd ⟨rfl, hs⟩ hv
  · rfl

/-- Real decryption equals ideal decryption (the real key has tag offset `0`). -/
theorem mp12Decrypt_eq_ideal (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (uvec : Fin n → ZMod (2 ^ w)) (hR : ∀ j p, (R j p).natAbs ≤ BR) (u : Fin n → ZMod 2)
    (ct : CtBody n mbar w) :
    mp12Decrypt P R ⟨taggedMatrix w Abar R 0, uvec⟩ u ct =
      mp12IdealDecrypt P ⟨taggedMatrix w Abar R 0, uvec⟩ u ct :=
  mp12DecryptWith_eq_ideal P Abar R 0 uvec hR hP.margin hP.margin_e u
    (fun hu => by simpa using frdMatrix_isUnit hP.hw hP.monic hP.irreducible hP.natDegree hu) ct

/-- **Punctured decryption** ([MicciancioPeikert2012], proof of Theorem 6.3): with the punctured
key `A* = taggedMatrix w Abar R (-H_{u*})`, trapdoor decryption with tag offset `-H_{u*}` agrees
with ideal decryption on every ciphertext (valid or malformed) for every tag `u ≠ u*`. -/
theorem mp12_punctured_decrypt_eq (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (uvec : Fin n → ZMod (2 ^ w)) (hR : ∀ j p, (R j p).natAbs ≤ BR)
    {ustar u : Fin n → ZMod 2} (hu : u ≠ ustar) (ct : CtBody n mbar w) :
    mp12DecryptWith P (-frdMatrix w P.f ustar) R
        ⟨taggedMatrix w Abar R (-frdMatrix w P.f ustar), uvec⟩ u ct =
      mp12IdealDecrypt P ⟨taggedMatrix w Abar R (-frdMatrix w P.f ustar), uvec⟩ u ct :=
  mp12DecryptWith_eq_ideal P Abar R _ uvec hR hP.margin hP.margin_e u (fun _ => by
    simpa [neg_add_eq_sub] using
      frdMatrix_sub_isUnit hP.hw hP.monic hP.irreducible hP.natDegree hu) ct

/-- Deterministic correctness of MP12 encryption/decryption. -/
theorem mp12Decrypt_encryptCore (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (uvec : Fin n → ZMod (2 ^ w)) (hR : ∀ j p, (R j p).natAbs ≤ BR) {u : Fin n → ZMod 2}
    (hu : u ≠ 0) (μ : Bool) (s : Fin n → ZMod (2 ^ w))
    {ebar : Fin mbar → ℤ} {e1 : Fin n × Fin w → ℤ} {e0 : ℤ}
    (hebar : ∀ j, (ebar j).natAbs ≤ P.Be) (he1 : ∀ p, (e1 p).natAbs ≤ P.B1)
    (he0 : e0.natAbs ≤ P.Be) :
    mp12Decrypt P R ⟨taggedMatrix w Abar R 0, uvec⟩ u
      (encryptCore P.f ⟨taggedMatrix w Abar R 0, uvec⟩ u μ s ebar e1 e0) = some μ := by
  have hH : (0 + frdMatrix w P.f u) * (0 + frdMatrix w P.f u)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (by simpa using frdMatrix_isUnit hP.hw hP.monic hP.irreducible hP.natDegree hu))
  have hs : IsShortErr P.Be P.B1 (Sum.elim ebar e1) := ⟨hebar, he1⟩
  have hinv := invertLWE_of_short Abar R hR hP.margin hP.margin_e hH s hs
  have := hP.margin_e
  unfold mp12Decrypt mp12DecryptWith encryptCore
  simp only [hu, ite_false]
  split_ifs with hv
  · simp only [toCols₁_taggedMatrix, tagMatrix_taggedMatrix, hinv]
    congr 1
    have h4 : 4 * e0.natAbs < 2 ^ w := by omega
    convert LWE.decode_eq_of_error (by have := hP.hw; omega) μ e0 h4 using 2
    simp only [LWE.encodeBit]
    push_cast
    ring
  · simp only [toCols₁_taggedMatrix, tagMatrix_taggedMatrix, hinv] at hv
    simp [hs] at hv

/-- `PMF.bind` only depends on the continuation on the support. -/
theorem bind_congr_support {α β : Type} {p : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff p a).mpr ha]

/-- A map that is constant on the support is a point mass. -/
theorem map_eq_pure_of_support {α β : Type} {p : PMF α} {f : α → β} {b : β}
    (h : ∀ a ∈ p.support, f a = b) : p.map f = PMF.pure b := by
  rw [← PMF.map_const p b, PMF.map, PMF.map]
  exact bind_congr_support fun a ha => by simp [h a ha]

/-- **Correctness** ([MicciancioPeikert2012], Section 6.3): for a nonzero tag, decryption
returns the encrypted bit with probability `1`. -/
theorem mp12_correct (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) {R : Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hR : R ∈ (ProbComp.eval P.trapS).support) (uvec : Fin n → ZMod (2 ^ w))
    {u : Fin n → ZMod 2} (hu : u ≠ 0) (μ : Bool) :
    ProbComp.eval (mp12Decrypt P R ⟨taggedMatrix w Abar R 0, uvec⟩ u <$>
      mp12Encrypt P ⟨taggedMatrix w Abar R 0, uvec⟩ u μ) = PMF.pure (some μ) := by
  rw [ProbComp.eval_map]
  refine map_eq_pure_of_support fun ct hct => ?_
  simp only [mp12Encrypt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hct
  obtain ⟨s, -, ebar, hebar, e1, he1, e0, he0, rfl⟩ := hct
  exact mp12Decrypt_encryptCore P hP Abar R uvec (hP.trap_le R hR) hu μ s (hP.ebar_le _ hebar)
    (natAbs_le_of_mem_support_sampleBox he1) (hP.e0_le _ he0)

/-- MP12 as a tag-based public-key encryption scheme. -/
noncomputable abbrev mp12Scheme (P : MP12Params n mbar w) : TagPKE where
  PK := PublicKey n mbar w
  SK := Matrix (Fin mbar) (Fin n × Fin w) ℤ
  Tag := Fin n → ZMod 2
  Ct := CtBody n mbar w
  keyGen := mp12KeyGen P
  encrypt := mp12Encrypt P
  decrypt := mp12Decrypt P

open Classical in
/-- Restrict a tagged oracle to tags different from `tag`. -/
noncomputable def restrictTo {T C : Type} (tag : T) (O : T → C → Option Bool) :
    T → C → Option Bool :=
  fun u ct => if u = tag then none else O u ct

/-- The common tail of all hybrids. -/
noncomputable def selTail (P : MP12Params n mbar w) (A : (mp12Scheme P).SelTagAdversary)
    (c : (Fin n → ZMod 2) × A.St) (pk : PublicKey n mbar w)
    (O : (Fin n → ZMod 2) → CtBody n mbar w → Option Bool) : Experiment := do
  let st ← A.attack c.2 pk O
  let μ ← ProbComp.uniform Bool
  let ct ← mp12Encrypt P pk c.1 μ
  let μ' ← A.guess st ct O
  return (μ' == μ)

theorem selTagGame_mp12 (P : MP12Params n mbar w) (A : (mp12Scheme P).SelTagAdversary) :
    (mp12Scheme P).selTagGame A = A.commit >>= fun c => mp12KeyGen P >>= fun k =>
      selTail P A c k.1 (restrictTo c.1 (mp12Decrypt P k.2 k.1)) := rfl

/-! ### Hop 1: real key → punctured key (leftover hash lemma, twice) -/

/-- The joint law of `(Abar, Abar R)`; its distance from uniform is the leftover-hash term. -/
noncomputable def lhlReal (P : MP12Params n mbar w) :
    PMF (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
      Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) :=
  ProbComp.eval do
    let Abar ← ProbComp.uniform (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    let R ← P.trapS
    return (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w)))

/-- The hybrid tail with public matrix `[Abar | -Y]` and ideal decryption. -/
noncomputable def idealTail (P : MP12Params n mbar w) (A : (mp12Scheme P).SelTagAdversary)
    (c : (Fin n → ZMod 2) × A.St)
    (x : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) × Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) :
    Game :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun uvec =>
    ProbComp.eval (selTail P A c ⟨Matrix.fromCols x.1 (-x.2), uvec⟩
      (restrictTo c.1 (mp12IdealDecrypt P ⟨Matrix.fromCols x.1 (-x.2), uvec⟩)))

/-- The punctured hybrid: public key `taggedMatrix w Abar R (-H_{u*})`, decryption through the
trapdoor with tag offset `-H_{u*}`. -/
noncomputable def puncturedGame (P : MP12Params n mbar w) (A : (mp12Scheme P).SelTagAdversary) :
    Experiment := do
  let c ← A.commit
  let Abar ← ProbComp.uniform (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
  let R ← P.trapS
  let uvec ← ProbComp.uniform (Fin n → ZMod (2 ^ w))
  let pk : PublicKey n mbar w := ⟨taggedMatrix w Abar R (-frdMatrix w P.f c.1), uvec⟩
  selTail P A c pk (restrictTo c.1 (mp12DecryptWith P (-frdMatrix w P.f c.1) R pk))

theorem eval_selTagGame_mp12 (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (A : (mp12Scheme P).SelTagAdversary) :
    ProbComp.eval ((mp12Scheme P).selTagGame A) =
      (ProbComp.eval A.commit).bind fun c => (lhlReal P).bind (idealTail P A c) := by
  rw [selTagGame_mp12]
  simp only [ProbComp.eval_bind, mp12KeyGen, lhlReal, idealTail, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun c => congrArg (PMF.bind _) (funext fun Abar =>
    bind_congr_support fun R hR => congrArg (PMF.bind _) (funext fun uvec => ?_)))
  have hA : taggedMatrix w Abar R 0 = Matrix.fromCols Abar (-(Abar * R.map Int.cast)) := by
    simp [taggedMatrix, taggedRightBlock]
  have hO : mp12Decrypt P R ⟨taggedMatrix w Abar R 0, uvec⟩ =
      mp12IdealDecrypt P ⟨taggedMatrix w Abar R 0, uvec⟩ :=
    funext₂ fun u ct => mp12Decrypt_eq_ideal P hP Abar R uvec (hP.trap_le R hR) u ct
  rw [hO, hA]

theorem eval_puncturedGame (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (A : (mp12Scheme P).SelTagAdversary) :
    ProbComp.eval (puncturedGame P A) =
      (ProbComp.eval A.commit).bind fun c => (lhlReal P).bind fun x =>
        idealTail P A c (x.1, x.2 + frdMatrix w P.f c.1 * gadgetMatrix w) := by
  simp only [puncturedGame, ProbComp.eval_bind, lhlReal, idealTail, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun c => congrArg (PMF.bind _) (funext fun Abar =>
    bind_congr_support fun R hR => congrArg (PMF.bind _) (funext fun uvec => ?_)))
  have hA : taggedMatrix w Abar R (-frdMatrix w P.f c.1) = Matrix.fromCols Abar
      (-(Abar * R.map Int.cast + frdMatrix w P.f c.1 * gadgetMatrix w)) := by
    rw [taggedMatrix, taggedRightBlock, neg_add, Matrix.neg_mul, sub_eq_add_neg, add_comm]
  have hO : restrictTo c.1 (mp12DecryptWith P (-frdMatrix w P.f c.1) R
        ⟨taggedMatrix w Abar R (-frdMatrix w P.f c.1), uvec⟩) =
      restrictTo c.1 (mp12IdealDecrypt P ⟨taggedMatrix w Abar R (-frdMatrix w P.f c.1), uvec⟩) := by
    funext u ct
    unfold restrictTo
    split_ifs with hu
    · rfl
    · exact mp12_punctured_decrypt_eq P hP Abar R uvec (hP.trap_le R hR) hu ct
  rw [hO, hA]

/-- **Hop 1** (real → punctured key): the advantage changes by at most twice the distance of
`(Abar, Abar R)` from uniform. -/
theorem advantage_real_punctured_le (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (A : (mp12Scheme P).SelTagAdversary) {lhl : ℝ≥0}
    (hlhl : Cslib.Probability.CloseTo (lhlReal P)
      (Cslib.Probability.PMF.uniformOfFintype _) lhl) :
    Game.advantage (ProbComp.eval ((mp12Scheme P).selTagGame A))
      (ProbComp.eval (puncturedGame P A)) ≤ 2 * lhl := by
  rw [eval_selTagGame_mp12 P hP, eval_puncturedGame P hP]
  refine Game.advantage_bind_le_of_support _ _ _ fun c _ => ?_
  have hU := Cslib.Probability.PMF.uniformOfFintype_bind_equiv
    ((Equiv.refl _).prodCongr (Equiv.addRight (frdMatrix w P.f c.1 * gadgetMatrix w)))
    (idealTail P A c)
  calc _ ≤ _ := Game.advantage_triangle _
        ((Cslib.Probability.PMF.uniformOfFintype _).bind (idealTail P A c)) _
    _ ≤ lhl + lhl := by
      refine add_le_add (Game.advantage_bind_le_of_closeTo hlhl _) ?_
      rw [← hU, Game.advantage_comm]
      exact Game.advantage_bind_le_of_closeTo hlhl _
    _ = 2 * lhl := (two_mul _).symm

/-! ### Hops 2 and 3: smudging and decision-LWE -/

/-- The LWE matrix whose rows are `u` followed by the columns of `Abar`. -/
def lweMatrix (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (uvec : Fin n → ZMod (2 ^ w)) :
    Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)) :=
  Fin.cons uvec Abarᵀ

/-- Recover `Abar` from an LWE matrix. -/
def lweAbar (M : Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w))) :
    Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) :=
  Matrix.of fun i j => M j.succ i

@[simp] theorem lweAbar_lweMatrix (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (uvec : Fin n → ZMod (2 ^ w)) : lweAbar (lweMatrix Abar uvec) = Abar := by
  ext i j; rfl

@[simp] theorem lweMatrix_zero (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (uvec : Fin n → ZMod (2 ^ w)) : lweMatrix Abar uvec 0 = uvec := rfl

/-- `(Abar, u) ↦ [u; Abarᵀ]` is a bijection. -/
def lweMatrixEquiv : (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w))) ≃
    Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)) where
  toFun x := lweMatrix x.1 x.2
  invFun M := (lweAbar M, M 0)
  left_inv x := by simp
  right_inv M := by
    ext i j
    exact Fin.cases rfl (fun k => rfl) i

theorem bind_uniform_lweMatrix {α : Type}
    (f : Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)) → PMF α) :
    (Cslib.Probability.PMF.uniformOfFintype _).bind f =
      (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind
        fun Abar => (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind
          fun uvec => f (lweMatrix Abar uvec) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv lweMatrixEquiv, PMF.bind_map,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp [PMF.bind_map, Function.comp_def, lweMatrixEquiv]

/-- The challenge built by the LWE reduction from the sample `b` and a fresh smudging error. -/
noncomputable def smudgedCt (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool) (e1 : Fin n × Fin w → ℤ) : CtBody n mbar w :=
  (Sum.elim (fun j => b j.succ)
      (-((fun j => b j.succ) ᵥ* R.map Int.cast) + (Int.cast ∘ e1 : _ → ZMod (2 ^ w))),
    b 0 + LWE.encodeBit w μ)

/-- The final stage of the LWE reduction. -/
noncomputable def redGuess (P : MP12Params n mbar w) (A : (mp12Scheme P).SelTagAdversary)
    (st : A.St) (O : (Fin n → ZMod 2) → CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool) :
    Experiment := do
  let e1 ← sampleBox (Fin n × Fin w) P.B1
  let μ' ← A.guess st (smudgedCt R b μ e1) O
  return (μ' == μ)

/-- The decision-LWE distinguisher built from a selective-tag adversary: it samples its own
trapdoor `R`, publishes the punctured key built from the LWE matrix, answers decryption queries
through the trapdoor, and embeds the LWE sample in the challenge. -/
noncomputable def mp12Reduction (P : MP12Params n mbar w) (A : (mp12Scheme P).SelTagAdversary)
    (M : Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w))) (b : Fin (mbar + 1) → ZMod (2 ^ w)) :
    Experiment := do
  let c ← A.commit
  let R ← P.trapS
  let pk : PublicKey n mbar w := ⟨taggedMatrix w (lweAbar M) R (-frdMatrix w P.f c.1), M 0⟩
  let O := restrictTo c.1 (mp12DecryptWith P (-frdMatrix w P.f c.1) R pk)
  let st ← A.attack c.2 pk O
  let μ ← ProbComp.uniform Bool
  redGuess P A st O R b μ

/-- The LWE error sampler `(e₀, e_bar)` of the reduction. -/
noncomputable def mp12ErrS (P : MP12Params n mbar w) : ProbComp (Fin (mbar + 1) → ZMod (2 ^ w)) :=
  do
  let ebar ← P.ebarS
  let e0 ← P.e0S
  return Fin.cons (e0 : ZMod (2 ^ w)) fun j => (ebar j : ZMod (2 ^ w))

/-- The punctured challenge is the reduction's challenge with the shifted error `e₁ + e_bar R`. -/
theorem encryptCore_punctured (f : (ZMod 2)[X]) (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (uvec : Fin n → ZMod (2 ^ w)) (u : Fin n → ZMod 2)
    (μ : Bool) (s : Fin n → ZMod (2 ^ w)) (ebar : Fin mbar → ℤ) (e1 : Fin n × Fin w → ℤ)
    (e0 : ℤ) :
    encryptCore f ⟨taggedMatrix w Abar R (-frdMatrix w f u), uvec⟩ u μ s ebar e1 e0 =
      smudgedCt R (lweMatrix Abar uvec *ᵥ s + Fin.cons (e0 : ZMod (2 ^ w))
        fun j => (ebar j : ZMod (2 ^ w))) μ (e1 + ebar ᵥ* R) := by
  set b : Fin (mbar + 1) → ZMod (2 ^ w) := lweMatrix Abar uvec *ᵥ s + Fin.cons (e0 : ZMod (2 ^ w))
    fun j => (ebar j : ZMod (2 ^ w))
  have hb0 : (fun j => b j.succ) = s ᵥ* Abar + Int.cast ∘ ebar := by
    funext j
    change (fun k => Abar k j) ⬝ᵥ s + _ = s ⬝ᵥ (fun k => Abar k j) + _
    rw [dotProduct_comm]; rfl
  have hc0 : b 0 = s ⬝ᵥ uvec + e0 := by
    change uvec ⬝ᵥ s + _ = _
    rw [dotProduct_comm]; rfl
  have hcast : (Int.cast ∘ (ebar ᵥ* R) : _ → ZMod (2 ^ w)) = (Int.cast ∘ ebar) ᵥ* R.map Int.cast :=
    funext (RingHom.map_vecMul (Int.castRingHom (ZMod (2 ^ w))) R ebar)
  rw [encryptCore, tagMatrix_taggedMatrix, neg_add_cancel]
  simp only [smudgedCt, hb0, hc0, trapdoorLWE, taggedMatrix, taggedRightBlock, Matrix.zero_mul,
    zero_sub, Matrix.vecMul_fromCols]
  refine Prod.ext (funext fun k => ?_) rfl
  rcases k with j | p
  · rfl
  · have := congrFun hcast p
    simp only [Function.comp_apply] at this
    simp only [Pi.add_apply, Sum.elim_inr, Function.comp_apply, Int.cast_add, this,
      Matrix.add_vecMul, Matrix.vecMul_neg, Matrix.vecMul_vecMul, Pi.neg_apply]
    abel

/-- Entrywise bound on `e_bar R`. -/
theorem natAbs_vecMul_le {Be BR : ℕ} {ebar : Fin mbar → ℤ}
    {R : Matrix (Fin mbar) (Fin n × Fin w) ℤ} (he : ∀ j, (ebar j).natAbs ≤ Be)
    (hR : ∀ j p, (R j p).natAbs ≤ BR) (p : Fin n × Fin w) :
    ((ebar ᵥ* R) p).natAbs ≤ mbar * BR * Be := by
  calc _ ≤ ∑ j, (ebar j * R j p).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _j : Fin mbar, Be * BR := by
      gcongr with j
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (he j) (hR j p)
    _ = _ := by simp; ring

/-- The smudging statistical-distance term `n w · mbar B_R B_e / (2 B₁ + 1)`. -/
noncomputable def smudgingBound (n w mbar BR Be B1 : ℕ) : ℝ≥0 :=
  ((n * w * (mbar * BR * Be) : ℕ) : ℝ≥0) / (2 * B1 + 1)

/-- `redGuess` with the smudging error shifted by `t`. -/
noncomputable def redGuessShift (P : MP12Params n mbar w) (A : (mp12Scheme P).SelTagAdversary)
    (st : A.St) (O : (Fin n → ZMod 2) → CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool)
    (t : Fin n × Fin w → ℤ) : Experiment := do
  let e1 ← sampleBox (Fin n × Fin w) P.B1
  let μ' ← A.guess st (smudgedCt R b μ (e1 + t)) O
  return (μ' == μ)

theorem eval_redGuessShift (P : MP12Params n mbar w) (A : (mp12Scheme P).SelTagAdversary)
    (st : A.St) (O : (Fin n → ZMod 2) → CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool)
    (t : Fin n × Fin w → ℤ) :
    ProbComp.eval (redGuessShift P A st O R b μ t) =
      (ProbComp.eval (sampleBox (Fin n × Fin w) P.B1)).bind fun e1 =>
        (ProbComp.eval (A.guess st (smudgedCt R b μ (e1 + t)) O)).bind fun a =>
          PMF.pure (a == μ) := by
  simp only [redGuessShift, ProbComp.eval_bind, ProbComp.eval_pure]

/-- One smudging step: shifting the fresh error by `t` costs at most the smudging bound. -/
theorem advantage_redGuessShift_le (P : MP12Params n mbar w) {BR : ℕ}
    (A : (mp12Scheme P).SelTagAdversary) (st : A.St)
    (O : (Fin n → ZMod 2) → CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool)
    {t : Fin n × Fin w → ℤ} (ht : ∀ p, (t p).natAbs ≤ mbar * BR * P.Be) :
    Game.advantage (ProbComp.eval (redGuessShift P A st O R b μ t))
      (ProbComp.eval (redGuess P A st O R b μ)) ≤ smudgingBound n w mbar BR P.Be P.B1 := by
  have h := Game.advantage_bind_le_of_closeTo (smudging_closeTo P.B1 t ht) fun e1 =>
    (ProbComp.eval (A.guess st (smudgedCt R b μ e1) O)).bind fun a => PMF.pure (a == μ)
  simp only [Fintype.card_prod, Fintype.card_fin, PMF.bind_map, Function.comp_def] at h
  simpa only [eval_redGuessShift, redGuess, smudgingBound, ProbComp.eval_bind,
    ProbComp.eval_pure] using h

/-- **Interval smudging** (zero Gaussians): shifting the uniform box `[-B₁, B₁]^{n w}` by
`e_bar R`, with `|e_bar| ≤ B_e` and `|R| ≤ B_R`, moves it by statistical distance at most
`n w · mbar B_R B_e / (2 B₁ + 1)`. -/
theorem smudging_tv_le {Be BR B1 : ℕ} {ebar : Fin mbar → ℤ}
    {R : Matrix (Fin mbar) (Fin n × Fin w) ℤ} (he : ∀ j, (ebar j).natAbs ≤ Be)
    (hR : ∀ j p, (R j p).natAbs ≤ BR) :
    Cslib.Probability.CloseTo
      ((ProbComp.eval (sampleBox (Fin n × Fin w) B1)).map (· + ebar ᵥ* R))
      (ProbComp.eval (sampleBox (Fin n × Fin w) B1)) (smudgingBound n w mbar BR Be B1) := by
  simpa [smudgingBound] using smudging_closeTo B1 (ebar ᵥ* R) (natAbs_vecMul_le he hR)

theorem advantage_punctured_lwe_le (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (A : (mp12Scheme P).SelTagAdversary) :
    Game.advantage (ProbComp.eval (puncturedGame P A))
      (LWE.realGame (ProbComp.eval (sampleSecret n w)) (ProbComp.eval (mp12ErrS P))
        (mp12Reduction P A)) ≤ smudgingBound n w mbar BR P.Be P.B1 := by
  simp only [puncturedGame, selTail, mp12Encrypt, LWE.realGame, LWE.eval_realExperiment,
    mp12Reduction, mp12ErrS, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    Cslib.Probability.PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind,
    bind_uniform_lweMatrix, lweAbar_lweMatrix, lweMatrix_zero]
  simp only [PMF.bind_comm _ (ProbComp.eval (sampleSecret n w))]
  simp only [PMF.bind_comm _ (ProbComp.eval P.ebarS)]
  simp only [PMF.bind_comm _ (ProbComp.eval P.e0S)]
  simp only [PMF.bind_comm _ (ProbComp.eval A.commit)]
  simp only [PMF.bind_comm _
    (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))))]
  simp only [PMF.bind_comm _ (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))]
  simp only [encryptCore_punctured, ← eval_redGuessShift]
  refine Game.advantage_bind_le_of_support _ _ _ fun uvec _ => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun Abar _ => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun c _ => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun e0 _ => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun ebar hebar => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun s _ => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun R hR => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun st _ => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun μ _ => ?_
  exact advantage_redGuessShift_le P A st _ R _ μ
    (natAbs_vecMul_le (hP.ebar_le _ hebar) (hP.trap_le _ hR))

/-- The reduction's last stage with the bit removed from the challenge. -/
noncomputable def redStage (P : MP12Params n mbar w) (A : (mp12Scheme P).SelTagAdversary)
    (st : A.St) (O : (Fin n → ZMod 2) → CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (b : Fin (mbar + 1) → ZMod (2 ^ w)) :
    ProbComp Bool := do
  let e1 ← sampleBox (Fin n × Fin w) P.B1
  A.guess st (smudgedCt R b false e1) O

theorem smudgedCt_sub_single (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (b : Fin (mbar + 1) → ZMod (2 ^ w)) (μ : Bool) (e1 : Fin n × Fin w → ℤ) :
    smudgedCt R (b - Pi.single 0 (LWE.encodeBit w μ)) μ e1 = smudgedCt R b false e1 := by
  simp [smudgedCt, LWE.encodeBit, Fin.succ_ne_zero]

/-- With a uniform LWE sample, the challenge carries no information about the bit. -/
theorem bind_uniform_redGuess (P : MP12Params n mbar w) (A : (mp12Scheme P).SelTagAdversary)
    (st : A.St) (O : (Fin n → ZMod 2) → CtBody n mbar w → Option Bool)
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (μ : Bool) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin (mbar + 1) → ZMod (2 ^ w))).bind
        (fun b => ProbComp.eval (redGuess P A st O R b μ)) =
      ((Cslib.Probability.PMF.uniformOfFintype _).bind
        fun b => ProbComp.eval (redStage P A st O R b)).map (· == μ) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv
    (Equiv.subRight (Pi.single 0 (LWE.encodeBit w μ)))]
  simp only [redGuess, redStage, ProbComp.eval_bind, ProbComp.eval_pure, Equiv.subRight_apply,
    smudgedCt_sub_single, PMF.map_bind]
  rfl

theorem bind_uniform_map_beq (X : PMF Bool) :
    (Cslib.Probability.PMF.uniformOfFintype Bool).bind (fun μ => X.map (· == μ)) =
      Cslib.Probability.PMF.uniformOfFintype Bool := by
  ext b
  simp only [PMF.bind_apply, PMF.map_apply, tsum_bool, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_bool]
  have hX : X true + X false = 1 := by simpa [tsum_bool] using X.tsum_coe
  cases b <;> simp [← mul_add, hX, add_comm (X false)]

/-- **Hop 3 endpoint**: against a uniform LWE sample the reduction's guess is a fair coin. -/
theorem randomGame_mp12Reduction (P : MP12Params n mbar w) (A : (mp12Scheme P).SelTagAdversary) :
    LWE.randomGame (mp12Reduction P A) = Cslib.Probability.PMF.uniformOfFintype Bool := by
  simp only [LWE.randomGame, LWE.eval_randomExperiment, mp12Reduction, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  simp only [PMF.bind_comm (Cslib.Probability.PMF.uniformOfFintype (Fin (mbar + 1) → ZMod (2 ^ w)))]
  simp only [bind_uniform_redGuess, bind_uniform_map_beq, PMF.bind_const]

/-- **Selective-tag CCA security of MP12** ([MicciancioPeikert2012], Theorem 6.3, with
interval smudging in place of Gaussians): the advantage of any selective-tag adversary is at
most twice the leftover-hash distance of `(Abar, Abar R)` from uniform, plus the smudging bound,
plus the decision-LWE advantage of the explicit reduction `mp12Reduction`. -/
theorem mp12_selectiveCCA1_advantage_le (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (A : (mp12Scheme P).SelTagAdversary) {lhl : ℝ≥0}
    (hlhl : Cslib.Probability.CloseTo (lhlReal P)
      (Cslib.Probability.PMF.uniformOfFintype _) lhl) :
    (mp12Scheme P).selTagAdvantage A ≤ 2 * lhl + smudgingBound n w mbar BR P.Be P.B1 +
      LWE.advantage (ProbComp.eval (sampleSecret n w)) (ProbComp.eval (mp12ErrS P))
        (mp12Reduction P A) := by
  rw [TagPKE.selTagAdvantage, Game.guessingAdvantage, LWE.advantage]
  have key := (Game.advantage_triangle (ProbComp.eval ((mp12Scheme P).selTagGame A))
    (ProbComp.eval (puncturedGame P A)) (LWE.randomGame (mp12Reduction P A))).trans
    (add_le_add le_rfl (Game.advantage_triangle _ (LWE.realGame (ProbComp.eval (sampleSecret n w))
      (ProbComp.eval (mp12ErrS P)) (mp12Reduction P A)) _))
  rw [randomGame_mp12Reduction P A, ← add_assoc] at key
  rw [← randomGame_mp12Reduction P A] at key ⊢
  exact key.trans (add_le_add (add_le_add (advantage_real_punctured_le P hP A hlhl)
    (advantage_punctured_lwe_le P hP A)) le_rfl)

/-! ### IND-CCA2 via strong one-time signatures (Section 6.2) -/

/-- **IND-CCA2 security of MP12 + strong one-time signatures** ([MicciancioPeikert2012],
Section 6.2): the CCA2 advantage is at most the selective-tag bound of
`mp12_selectiveCCA1_advantage_le` for `cca2ToSelTag`, plus the strong one-time forging advantage
of `cca2ToForger`. -/
theorem mp12_cca2_of_selectiveCCA1_and_strongOTS (P : MP12Params n mbar w) {BR : ℕ}
    (hP : P.Valid BR) {OTS : StrongOTS (CtBody n mbar w)} (encodeVK : OTS.VK → Fin n → ZMod 2)
    (henc : Function.Injective encodeVK)
    (A : CCA2Adversary (PublicKey n mbar w) (OTS.VK × CtBody n mbar w × OTS.Sig)) {lhl : ℝ≥0}
    (hlhl : Cslib.Probability.CloseTo (lhlReal P)
      (Cslib.Probability.PMF.uniformOfFintype _) lhl) :
    (mp12Scheme P).cca2Advantage encodeVK A ≤ 2 * lhl + smudgingBound n w mbar BR P.Be P.B1 +
      LWE.advantage (ProbComp.eval (sampleSecret n w)) (ProbComp.eval (mp12ErrS P))
        (mp12Reduction P ((mp12Scheme P).cca2ToSelTag encodeVK A)) +
      OTS.sEUF1Adv ((mp12Scheme P).cca2ToForger encodeVK A) :=
  ((mp12Scheme P).cca2_of_selTag_and_strongOTS encodeVK henc A).trans
    (add_le_add (mp12_selectiveCCA1_advantage_le P hP _ hlhl) le_rfl)

/-! ### Non-vacuity: `n = 2`, `f = X² + X + 1`, `w = 10` -/

/-- Concrete parameters: `mbar = 1`, `B_e = 1`, `B₁ = 100`, centered-binomial trapdoor entries
in `[-1, 1]`, and box errors. -/
noncomputable def exampleParams : MP12Params 2 1 10 where
  f := X ^ 2 + X + 1
  Be := 1
  B1 := 100
  trapS := sampleTrapdoorMatrix 1 2 10 1
  ebarS := sampleBox (Fin 1) 1
  e0S := (fun e => e ()) <$> sampleBox Unit 1

/-- The concrete parameters satisfy all hypotheses (`B_R = 1`, `4 (100 + 1) < 2 ^ 10`). -/
theorem exampleParams_valid : exampleParams.Valid 1 where
  hw := by norm_num
  monic := monic_X_sq_add_X_add_one
  irreducible := irreducible_X_sq_add_X_add_one
  natDegree := natDegree_X_sq_add_X_add_one
  trap_le R hR := (mem_support_sampleTrapdoorMatrix_iff 1 2 10 1 R).mp hR
  ebar_le _ he := natAbs_le_of_mem_support_sampleBox he
  e0_le e he := by
    simp only [exampleParams, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact natAbs_le_of_mem_support_sampleBox hx ()
  margin := by norm_num [exampleParams]
  margin_e := by norm_num [exampleParams]

/-- Exact encryption/decryption roundtrip for the concrete parameters, with probability `1`. -/
theorem mp12_correct_example (Abar : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 10)))
    {R : Matrix (Fin 1) (Fin 2 × Fin 10) ℤ} (hR : R ∈ (ProbComp.eval exampleParams.trapS).support)
    (uvec : Fin 2 → ZMod (2 ^ 10)) {u : Fin 2 → ZMod 2} (hu : u ≠ 0) (μ : Bool) :
    ProbComp.eval (mp12Decrypt exampleParams R ⟨taggedMatrix 10 Abar R 0, uvec⟩ u <$>
      mp12Encrypt exampleParams ⟨taggedMatrix 10 Abar R 0, uvec⟩ u μ) = PMF.pure (some μ) :=
  mp12_correct exampleParams exampleParams_valid Abar hR uvec hu μ

end MP12

end PaperLib.InformationTheory.Cryptography.LatticeEncryption
