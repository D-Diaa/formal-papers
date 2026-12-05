module

public import PaperLib.GroupTheory.Braid.GarsideTwist
public import PaperLib.KnotTheory.JonesPolynomial.ConnectedSum

/-!
# Garside Half-Twists, Block Braiding, and the Disjoint-Union Semigroup

Strand-count congruences, strand reversal, sweep braids, Garside's half-twist and central full
twist, block-exchange conjugation, top and bottom Markov stabilizations, outer connected-sum
stabilizations, and the commutative disjoint-union semigroup `MarkovQuotient`.

## Main declarations

- `PaperLib.BraidGroup.congr`, `PaperLib.BraidGroup.fullAscSweep`,
  `PaperLib.BraidGroup.fullDescSweep`, `PaperLib.BraidGroup.blockExchange`, together with
  additional lemmas on `BraidGroup.strandRev`, `BraidGroup.halfTwist`, and `BraidGroup.fullTwist`.
- `PaperLib.MarkovBraid.strandRev`, `PaperLib.MarkovBraid.congr`,
  `PaperLib.MarkovBraid.markovSetoid`, `PaperLib.MarkovQuotient`,
  `PaperLib.MarkovBraid.toMarkovQuotient`, `PaperLib.MarkovQuotient.disjointUnion`,
  `PaperLib.MarkovQuotient.componentCount`, `PaperLib.MarkovQuotient.mirrorMulAut`,
  `PaperLib.MarkovQuotient.reverseMulAut`.
-/

public section

namespace PaperLib

open TauCeti

namespace BraidGroup

open TauCeti.BraidGroup

/-- Multiplicative isomorphism between Artin braid groups of equal strand counts. -/
def congr {a b : ℕ} (h : a = b) : BraidGroup a ≃* BraidGroup b where
  toFun := lift (fun i ↦ sigma (Fin.cast (congrArg (· - 1) h) i))
    (fun hc ↦ sigma_mul_sigma_comm (by simpa using hc))
    (fun hb ↦ sigma_braid (by simpa using hb))
  invFun := lift (fun i ↦ sigma (Fin.cast (congrArg (· - 1) h.symm) i))
    (fun hc ↦ sigma_mul_sigma_comm (by simpa using hc))
    (fun hb ↦ sigma_braid (by simpa using hb))
  left_inv g := DFunLike.congr_fun (hom_ext fun i ↦ by simp :
    (lift (fun i ↦ sigma (Fin.cast (congrArg (· - 1) h.symm) i)) _ _).comp
      (lift (fun i ↦ sigma (Fin.cast (congrArg (· - 1) h) i)) _ _) = .id _) g
  right_inv g := DFunLike.congr_fun (hom_ext fun i ↦ by simp :
    (lift (fun i ↦ sigma (Fin.cast (congrArg (· - 1) h) i)) _ _).comp
      (lift (fun i ↦ sigma (Fin.cast (congrArg (· - 1) h.symm) i)) _ _) = .id _) g
  map_mul' := map_mul _

/-- Defining equation for `BraidGroup.congr` via `BraidGroup.lift`. -/
theorem congr_def {a b : ℕ} (h : a = b) (g : BraidGroup a) :
    congr h g = lift (fun i ↦ sigma (Fin.cast (congrArg (· - 1) h) i))
      (fun hc ↦ sigma_mul_sigma_comm (by simpa using hc))
      (fun hb ↦ sigma_braid (by simpa using hb)) g := (rfl)

/-- Strand-count congruence maps standard generators `sigma i` by casting the index. -/
@[simp, grind =] theorem congr_sigma {a b : ℕ} (h : a = b) (i : Fin (a - 1)) :
    congr h (sigma i) = sigma (Fin.cast (congrArg (· - 1) h) i) := by rw [congr_def, lift_sigma]

/-- Strand-count congruence along a reflexive equality is `MulEquiv.refl`. -/
@[simp] theorem congr_refl {a : ℕ} (h : a = a) : congr h = MulEquiv.refl (BraidGroup a) := by
  ext g : 1; exact DFunLike.congr_fun (hom_ext fun i ↦ by simp : (congr h).toMonoidHom = .id _) g

/-- The inverse of `BraidGroup.congr h` is `BraidGroup.congr h.symm`. -/
@[simp] theorem congr_symm {a b : ℕ} (h : a = b) : (congr h).symm = congr h.symm :=
  MulEquiv.ext fun _ ↦ rfl

/-- Composing strand-count congruences composes the underlying equalities. -/
theorem congr_trans {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) :
    (congr h₁).trans (congr h₂) = congr (h₁.trans h₂) := by subst h₁; subst h₂; ext; simp

/-- Applying two consecutive strand-count congruences equals applying their composite. -/
@[simp] theorem congr_congr {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (g : BraidGroup a) :
    congr h₂ (congr h₁ g) = congr (h₁.trans h₂) g := by rw [← MulEquiv.trans_apply, congr_trans]

/-- Strand-count congruence preserves the Artin exponent sum. -/
theorem exponentSum_congr {a b : ℕ} (h : a = b) (g : BraidGroup a) :
    ArtinGroup.exponentSum _ (congr h g) = ArtinGroup.exponentSum _ g := by subst h; simp

/-- Strand-count congruence intertwines `permHom` with `finCongr`. -/
@[simp] theorem permHom_congr {a b : ℕ} (h : a = b) (g : BraidGroup a) :
    permHom b (congr h g) = (finCongr h).permCongr (permHom a g) := by subst h; ext; simp

/-- Orientation reversal commutes with bottom-block embedding `castAdd`. -/
@[simp] theorem reverse_castAdd {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1)) :
    reverse (castAdd m b) = castAdd m (reverse b) := by
  induction b using sigma_induction_on with
  | sigma | one => simp
  | mul _ _ hx hy => rw [map_mul, reverse_mul, reverse_mul, map_mul, hx, hy]
  | inv _ hx => rw [map_inv, reverse_inv, reverse_inv, map_inv, hx]

/-- Orientation reversal commutes with top-block shifting `natAdd`. -/
@[simp] theorem reverse_natAdd (n : ℕ) {m : ℕ} (b : BraidGroup (m + 1)) :
    reverse (natAdd n b) = natAdd n (reverse b) := by
  induction b using sigma_induction_on with
  | sigma | one => simp
  | mul _ _ hx hy => rw [map_mul, reverse_mul, reverse_mul, map_mul, hx, hy]
  | inv _ hx => rw [map_inv, reverse_inv, reverse_inv, map_inv, hx]

/-- Adding `m + 1` top strands factors as adding `m` strands followed by `strandIncl`. -/
theorem castAdd_succ {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1)) :
    castAdd (m + 1) b = strandIncl (castAdd m b) :=
  DFunLike.congr_fun (hom_ext fun i ↦ by
    rw [castAdd_sigma, MonoidHom.comp_apply, castAdd_sigma, strandIncl_sigma]; rfl :
    (castAdd (m + 1) : BraidGroup (n + 1) →* _) = strandIncl.comp (castAdd m)) b

/-- Shifting onto the top strands commutes with adding an uncrossed top strand via `strandIncl`. -/
theorem natAdd_strandIncl (n : ℕ) {m : ℕ} (b : BraidGroup (m + 1)) :
    natAdd n (strandIncl b) = strandIncl (natAdd n b) :=
  DFunLike.congr_fun (hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, strandIncl_sigma, natAdd_sigma, natAdd_sigma,
      strandIncl_sigma]; congr 1 :
    (natAdd n : BraidGroup (m + 2) →* _).comp strandIncl = strandIncl.comp (natAdd n)) b

private lemma congr_hom_ext {a b c : ℕ} (h : b = c) {f : BraidGroup (a + 1) →* BraidGroup b}
    {g : BraidGroup (a + 1) →* BraidGroup c}
    (hfg : ∀ i : Fin a, congr h (f (sigma i)) = g (sigma i)) (x : BraidGroup (a + 1)) :
    congr h (f x) = g x :=
  DFunLike.congr_fun (hom_ext fun i ↦ by simpa using hfg i : (congr h).toMonoidHom.comp f = g) x

private lemma congr_castAdd_strandIncl {n m : ℕ} (b : BraidGroup (n + 1)) :
    congr (by omega : (n + 1) + m + 1 = n + m + 2) (castAdd m (strandIncl b)) =
      castAdd (m + 1) b :=
  congr_hom_ext _ (f := (castAdd m).comp strandIncl) (g := castAdd (m + 1))
    (fun i ↦ by simp only [MonoidHom.comp_apply, strandIncl_sigma, castAdd_sigma, congr_sigma]
                congr 1) b

private lemma strandRev_congr {a b : ℕ} (h : a = b) (g : BraidGroup a) :
    strandRev b (congr h g) = congr h (strandRev a g) := by subst h; simp

/-- Strand reversal exchanges bottom-block embeddings `castAdd` and top-block shifts `natAdd`. -/
theorem strandRev_castAdd {n m : ℕ} (g : BraidGroup (n + 1)) :
    strandRev (n + m + 1) (castAdd m g) =
      congr (by omega : m + n + 1 = n + m + 1) (natAdd m (strandRev (n + 1) g)) :=
  (congr_hom_ext _ (f := (natAdd m).comp (strandRev (n + 1)).toMonoidHom)
    (g := (strandRev (n + m + 1)).toMonoidHom.comp (castAdd m))
    (fun i ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, castAdd_sigma, strandRev_sigma,
        natAdd_sigma, congr_sigma]
      congr 1; ext; simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_cast, Fin.val_natAdd]
      have := i.isLt; omega) g).symm

/-- Strand reversal exchanges top-block shifts `natAdd` and bottom-block embeddings `castAdd`. -/
theorem strandRev_natAdd {n m : ℕ} (g : BraidGroup (m + 1)) :
    strandRev (n + m + 1) (natAdd n g) =
      congr (by omega : m + n + 1 = n + m + 1) (castAdd n (strandRev (m + 1) g)) :=
  (congr_hom_ext _ (f := (castAdd n).comp (strandRev (m + 1)).toMonoidHom)
    (g := (strandRev (n + m + 1)).toMonoidHom.comp (natAdd n))
    (fun i ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, natAdd_sigma, strandRev_sigma,
        castAdd_sigma, congr_sigma]
      congr 1; ext; simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd]
      have := i.isLt; omega) g).symm

/-- Strand reversal intertwines `strandIncl` with single-strand top shift `natAdd 1`. -/
theorem strandRev_strandIncl {n : ℕ} (g : BraidGroup (n + 1)) :
    strandRev (n + 2) (strandIncl g) =
      congr (by omega : 1 + n + 1 = n + 2) (natAdd 1 (strandRev (n + 1) g)) := by
  rw [← castAdd_one, strandRev_castAdd]

/-- Strand reversal intertwines single-strand top shift `natAdd 1` with `strandIncl`. -/
theorem strandRev_natAdd_one {n : ℕ} (g : BraidGroup (n + 1)) :
    congr (by omega : 1 + n + 1 = n + 2) (strandRev (1 + n + 1) (natAdd 1 g)) =
      strandIncl (strandRev (n + 1) g) := by
  rw [strandRev_natAdd, congr_congr, congr_refl, MulEquiv.refl_apply, castAdd_one]

/-- The full ascending sweep braid `α_n = σ_0 σ_1 ⋯ σ_{n-1} ∈ BraidGroup (n + 1)`. -/
def fullAscSweep : (n : ℕ) → BraidGroup (n + 1)
  | 0 => 1
  | n + 1 => strandIncl (fullAscSweep n) * sigma (Fin.last n)

/-- The full descending sweep braid `δ_n = σ_{n-1} ⋯ σ_1 σ_0 ∈ BraidGroup (n + 1)`. -/
def fullDescSweep : (n : ℕ) → BraidGroup (n + 1)
  | 0 => 1
  | n + 1 => sigma (Fin.last n) * strandIncl (fullDescSweep n)

/-- The `0`-step full ascending sweep is the trivial `1`-strand braid. -/
@[simp, grind =] theorem fullAscSweep_zero : fullAscSweep 0 = 1 := (rfl)

/-- Recursive step for the full ascending sweep `fullAscSweep (n + 1)`. -/
@[simp, grind =] theorem fullAscSweep_succ (n : ℕ) :
    fullAscSweep (n + 1) = strandIncl (fullAscSweep n) * sigma (Fin.last n) := (rfl)

/-- The `0`-step full descending sweep is the trivial `1`-strand braid. -/
@[simp, grind =] theorem fullDescSweep_zero : fullDescSweep 0 = 1 := (rfl)

/-- Recursive step for the full descending sweep `fullDescSweep (n + 1)`. -/
@[simp, grind =] theorem fullDescSweep_succ (n : ℕ) :
    fullDescSweep (n + 1) = sigma (Fin.last n) * strandIncl (fullDescSweep n) := (rfl)

private lemma congr_natAdd_one_strandIncl {n : ℕ} (g : BraidGroup (n + 1)) :
    congr (by omega : 1 + (n + 1) + 1 = n + 3) (natAdd 1 (strandIncl g)) =
      strandIncl (congr (by omega : 1 + n + 1 = n + 2) (natAdd 1 g)) :=
  congr_hom_ext _ (f := (natAdd 1).comp strandIncl)
    (g := strandIncl.comp ((congr (by omega : 1 + n + 1 = n + 2)).toMonoidHom.comp (natAdd 1)))
    (fun i ↦ by simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, strandIncl_sigma,
                  natAdd_sigma, congr_sigma]; congr 1) g

/-- Shifting `fullDescSweep n` onto the top `n + 1` strands and right-multiplying by `sigma 0`
yields `fullDescSweep (n + 1)`. -/
theorem natAdd_one_fullDescSweep_mul_sigma_zero (n : ℕ) :
    congr (by omega : 1 + n + 1 = n + 2) (natAdd 1 (fullDescSweep n)) * sigma (0 : Fin (n + 1)) =
      fullDescSweep (n + 1) := by
  induction n with
  | zero =>
    rw [fullDescSweep_succ, fullDescSweep_zero, map_one, map_one, map_one, one_mul, mul_one]; rfl
  | succ n ih =>
    rw [fullDescSweep_succ (n + 1), fullDescSweep_succ n, map_mul, map_mul, natAdd_sigma,
      congr_sigma, congr_natAdd_one_strandIncl,
      show Fin.cast _ (Fin.natAdd 1 (Fin.last n)) = Fin.last (n + 1)
        from Fin.ext (by simp; omega), mul_assoc,
      show sigma (n := n + 3) (0 : Fin (n + 2)) = strandIncl (sigma (0 : Fin (n + 1))) by
        rw [strandIncl_sigma]; rfl, ← map_mul, ih, fullDescSweep_succ]

/-- Strand reversal maps the full ascending sweep `fullAscSweep n` to `fullDescSweep n`. -/
@[simp] theorem strandRev_fullAscSweep (n : ℕ) :
    strandRev (n + 1) (fullAscSweep n) = fullDescSweep n := by
  induction n with
  | zero => simp
  | succ n ih => rw [fullAscSweep_succ, map_mul, strandRev_strandIncl, ih, strandRev_sigma,
      Fin.rev_last, natAdd_one_fullDescSweep_mul_sigma_zero]

/-- Strand reversal maps the full descending sweep `fullDescSweep n` to `fullAscSweep n`. -/
@[simp] theorem strandRev_fullDescSweep (n : ℕ) :
    strandRev (n + 1) (fullDescSweep n) = fullAscSweep n := by
  rw [← strandRev_fullAscSweep, strandRev_strandRev]

private lemma fullAscSweep_mul_sigma_castSucc :
    ∀ {n : ℕ} (i : Fin n),
      fullAscSweep (n + 1) * sigma (n := n + 2) i.castSucc =
        sigma (n := n + 2) i.succ * fullAscSweep (n + 1)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [fullAscSweep_succ (n + 1), fullAscSweep_succ n, map_mul, strandIncl_sigma, Fin.succ_last]
      have hbraid : sigma (n := n + 3) ((Fin.last n).castSucc : Fin (n + 2)) *
          sigma (Fin.last (n + 1)) * sigma ((Fin.last n).castSucc : Fin (n + 2)) =
          sigma (Fin.last (n + 1)) * sigma ((Fin.last n).castSucc : Fin (n + 2)) *
            sigma (Fin.last (n + 1)) := sigma_braid (Or.inl (by simp))
      have hcomm := commute_sigma_last_strandIncl_strandIncl (fullAscSweep n)
      simp only [mul_assoc]; rw [← mul_assoc (sigma _), hbraid]; simp only [← mul_assoc, hcomm.eq]
    | cast j =>
      have hcomm :
          sigma (n := n + 3) (Fin.last (n + 1)) * sigma (j.castSucc.castSucc : Fin (n + 2)) =
            sigma (j.castSucc.castSucc : Fin (n + 2)) * sigma (Fin.last (n + 1)) :=
        sigma_mul_sigma_comm (Or.inr (by simp))
      rw [fullAscSweep_succ, mul_assoc, hcomm, ← strandIncl_sigma, ← mul_assoc, ← map_mul,
        fullAscSweep_mul_sigma_castSucc j, map_mul, strandIncl_sigma, mul_assoc,
        ← Fin.succ_castSucc]

/-- The full ascending sweep `fullAscSweep (n + 1)` intertwines `strandIncl` with `natAdd 1`. -/
theorem fullAscSweep_mul_strandIncl {n : ℕ} (g : BraidGroup (n + 1)) :
    fullAscSweep (n + 1) * strandIncl g =
      congr (by omega : 1 + n + 1 = n + 2) (natAdd 1 g) * fullAscSweep (n + 1) := by
  have hg := congr_hom_ext (by omega : 1 + n + 1 = n + 2) (f := natAdd 1)
    (g := (MulAut.conj (fullAscSweep (n + 1))).toMonoidHom.comp strandIncl)
    (fun i ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        strandIncl_sigma, natAdd_sigma, congr_sigma]
      rw [show Fin.cast _ (Fin.natAdd 1 i) = i.succ from Fin.ext (by simp),
        fullAscSweep_mul_sigma_castSucc, mul_inv_cancel_right]) g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hg
  rw [hg, inv_mul_cancel_right]

/-- The full descending sweep `fullDescSweep (n + 1)` intertwines `natAdd 1` with `strandIncl`. -/
theorem fullDescSweep_mul_natAdd_one {n : ℕ} (g : BraidGroup (n + 1)) :
    fullDescSweep (n + 1) * congr (by omega : 1 + n + 1 = n + 2) (natAdd 1 g) =
      strandIncl g * fullDescSweep (n + 1) := by
  have h := congrArg (strandRev (n + 2)) (fullAscSweep_mul_strandIncl (strandRev (n + 1) g))
  rwa [map_mul, map_mul, strandRev_fullAscSweep, strandRev_strandIncl, strandRev_strandRev,
    strandRev_congr, strandRev_natAdd_one, strandRev_strandRev] at h

/-- Squaring `fullDescSweep (n + 1)` splits off `strandIncl (fullDescSweep n)` on the left and
`sigma 0` on the right. -/
theorem fullDescSweep_sq (n : ℕ) :
    fullDescSweep (n + 1) ^ 2 =
      strandIncl (fullDescSweep n) * fullDescSweep (n + 1) * sigma (0 : Fin (n + 1)) := by
  rw [sq]; nth_rw 2 [← natAdd_one_fullDescSweep_mul_sigma_zero n]
  rw [← mul_assoc, fullDescSweep_mul_natAdd_one]

private lemma exponentSum_fullDescSweep (n : ℕ) :
    ArtinGroup.exponentSum _ (fullDescSweep n) = Multiplicative.ofAdd (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fullDescSweep_succ, map_mul, exponentSum_sigma, exponentSum_strandIncl, ih, ← ofAdd_add]
    congr 1; omega

private lemma fullDescSweep_eq_descSweep (m : ℕ) :
    fullDescSweep m = descSweep (m + 1) 0 m := by
  induction m with
  | zero => rw [fullDescSweep_zero, descSweep_zero]
  | succ m ih =>
    rw [fullDescSweep_succ, ih, strandIncl_descSweep (by omega), descSweep_succ, zero_add,
      sigmaNat_eq_sigma (by omega : m < m + 2 - 1)]
    rfl

/-- Recursive equation for `BraidGroup.halfTwist` on `n + 2` strands. -/
theorem halfTwist_succ_succ (n : ℕ) :
    halfTwist (n + 2) = strandIncl (halfTwist (n + 1)) * fullDescSweep (n + 1) := by
  rw [halfTwist_def (n + 2), partialHalfTwist_succ, ← strandIncl_halfTwist,
    ← fullDescSweep_eq_descSweep]

/-- Conjugation by Garside's half-twist `halfTwist s` equals `strandRev s`. -/
theorem halfTwist_conj (s : ℕ) (g : BraidGroup s) :
    halfTwist s * g * (halfTwist s)⁻¹ = strandRev s g :=
  DFunLike.congr_fun (hom_ext fun i ↦ by
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, halfTwist_mul_sigma, mul_inv_cancel_right,
      MulEquiv.coe_toMonoidHom, strandRev_sigma] :
    (MulAut.conj (halfTwist s)).toMonoidHom = (strandRev s).toMonoidHom) g

/-- Left multiplication by `halfTwist s` moves any braid `g` past `halfTwist s` as
`strandRev s g`. -/
theorem halfTwist_mul (s : ℕ) (g : BraidGroup s) :
    halfTwist s * g = strandRev s g * halfTwist s := by
  rw [← halfTwist_conj s g, inv_mul_cancel_right]

private lemma halfTwist_inv_conj (s : ℕ) (g : BraidGroup s) :
    (halfTwist s)⁻¹ * g * halfTwist s = strandRev s g :=
  (strandRev_apply_eq_conj_halfTwist s g).symm

/-- Alternative top-block decomposition `Δ_{n+2} = ι_{1,n}^+(Δ_{n+1}) * α_{n+1}`. -/
theorem halfTwist_eq_natAdd_one_mul_fullAscSweep (n : ℕ) :
    halfTwist (n + 2) =
      congr (by omega : 1 + n + 1 = n + 2) (natAdd 1 (halfTwist (n + 1))) *
        fullAscSweep (n + 1) := by
  conv_lhs => rw [← strandRev_halfTwist (n + 2), halfTwist_succ_succ]
  rw [map_mul, strandRev_strandIncl, strandRev_halfTwist, strandRev_fullDescSweep]

/-- Twice the Artin exponent sum of `halfTwist s` equals `s * (s - 1)`. -/
theorem two_mul_exponentSum_halfTwist :
    ∀ s : ℕ,
      2 * Multiplicative.toAdd (ArtinGroup.exponentSum _ (halfTwist s)) = (s : ℤ) * ((s : ℤ) - 1)
  | 0 | 1 => by simp
  | n + 2 => by
    have ih := two_mul_exponentSum_halfTwist (n + 1)
    rw [halfTwist_succ_succ, map_mul, toAdd_mul, exponentSum_strandIncl, exponentSum_fullDescSweep,
      toAdd_ofAdd, mul_add]
    push_cast at ih ⊢; linarith

/-- The additive Artin exponent sum of the full twist `fullTwist s` equals `s * (s - 1)`. -/
theorem toAdd_exponentSum_fullTwist (s : ℕ) :
    Multiplicative.toAdd (ArtinGroup.exponentSum _ (fullTwist s)) = (s : ℤ) * ((s : ℤ) - 1) := by
  rw [fullTwist_def, sq, map_mul, toAdd_mul, ← two_mul, two_mul_exponentSum_halfTwist]

/-- Strand-count congruence transports `halfTwist a` to `halfTwist b`. -/
@[simp] theorem congr_halfTwist {a b : ℕ} (h : a = b) : congr h (halfTwist a) = halfTwist b := by
  subst h; simp

/-- The block-exchange conjugator `χ_{n,m} ∈ BraidGroup ((n + 1) + m + 1)`. -/
def blockExchange (n m : ℕ) : BraidGroup ((n + 1) + m + 1) :=
  halfTwist ((n + 1) + m + 1) * castAdd m (strandIncl (halfTwist (n + 1))⁻¹) *
    natAdd (n + 1) (halfTwist (m + 1))⁻¹

/-- Defining equation for `BraidGroup.blockExchange`. -/
theorem blockExchange_def (n m : ℕ) :
    blockExchange n m = halfTwist ((n + 1) + m + 1) *
      castAdd m (strandIncl (halfTwist (n + 1))⁻¹) *
      natAdd (n + 1) (halfTwist (m + 1))⁻¹ := (rfl)

/-- Transporting `blockExchange n m` to `BraidGroup (n + m + 2)`. -/
theorem congr_blockExchange (n m : ℕ) :
    congr (by omega : (n + 1) + m + 1 = n + m + 2) (blockExchange n m) =
      halfTwist (n + m + 2) * castAdd (m + 1) (halfTwist (n + 1))⁻¹ *
        congr (by omega : (n + 1) + m + 1 = n + m + 2)
          (natAdd (n + 1) (halfTwist (m + 1))⁻¹) := by
  rw [blockExchange_def, map_mul, map_mul, congr_halfTwist, congr_castAdd_strandIncl]

private lemma congr_strandRev_castAdd_strandIncl {n m : ℕ} (b : BraidGroup (n + 1)) :
    congr (by omega : (n + 1) + m + 1 = (m + 1) + n + 1)
        (strandRev ((n + 1) + m + 1) (castAdd m (strandIncl b))) =
      natAdd (m + 1) (strandRev (n + 1) b) :=
  congr_hom_ext _ (f := (strandRev ((n + 1) + m + 1)).toMonoidHom.comp
      ((castAdd m).comp strandIncl))
    (g := (natAdd (m + 1)).comp (strandRev (n + 1)).toMonoidHom)
    (fun i ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, strandIncl_sigma, castAdd_sigma,
        strandRev_sigma, congr_sigma, natAdd_sigma]
      congr 1; ext; simp only [Fin.val_cast, Fin.val_rev, Fin.val_castAdd, Fin.val_castSucc,
        Fin.val_natAdd]; have := i.isLt; omega) b

private lemma congr_strandRev_natAdd_succ {n m : ℕ} (b : BraidGroup (m + 1)) :
    congr (by omega : (n + 1) + m + 1 = (m + 1) + n + 1)
        (strandRev ((n + 1) + m + 1) (natAdd (n + 1) b)) =
      castAdd n (strandIncl (strandRev (m + 1) b)) :=
  congr_hom_ext _ (f := (strandRev ((n + 1) + m + 1)).toMonoidHom.comp (natAdd (n + 1)))
    (g := (castAdd n).comp (strandIncl.comp (strandRev (m + 1)).toMonoidHom))
    (fun i ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, natAdd_sigma, strandRev_sigma,
        congr_sigma, strandIncl_sigma, castAdd_sigma]
      congr 1; ext; simp only [Fin.val_cast, Fin.val_rev, Fin.val_natAdd, Fin.val_castAdd,
        Fin.val_castSucc]; have := i.isLt; omega) b

/-- Conjugating a disjoint-block product by `blockExchange n m` swaps the two blocks. -/
theorem blockExchange_conj {n m : ℕ} (g₁ : BraidGroup (n + 1)) (g₂ : BraidGroup (m + 1)) :
    congr (by omega : (n + 1) + m + 1 = (m + 1) + n + 1)
        (blockExchange n m * (castAdd m (strandIncl g₁) * natAdd (n + 1) g₂) *
          (blockExchange n m)⁻¹) =
      castAdd n (strandIncl g₂) * natAdd (m + 1) g₁ := by
  let u₁ := castAdd m (strandIncl (halfTwist (n + 1)))
  let u₂ := natAdd (n + 1) (halfTwist (m + 1))
  let x₁ := castAdd m (strandIncl g₁); let x₂ := natAdd (n + 1) g₂
  have hc_x₁_u₂ : Commute x₁ u₂ := commute_castAdd_strandIncl_natAdd_succ _ _
  have hc_u₁_x₂ : Commute u₁ x₂ := commute_castAdd_strandIncl_natAdd_succ _ _
  have hc_u₁_u₂ : Commute u₁ u₂ := commute_castAdd_strandIncl_natAdd_succ _ _
  have hc3 := (hc_u₁_u₂.inv_right.symm.mul_left hc_u₁_x₂.symm).mul_left hc_u₁_u₂.symm
  have hinner : (u₁⁻¹ * u₂⁻¹) * (x₁ * x₂) * (u₁⁻¹ * u₂⁻¹)⁻¹ =
      (u₁⁻¹ * x₁ * u₁) * (u₂⁻¹ * x₂ * u₂) := by
    rw [show (u₁⁻¹ * u₂⁻¹)⁻¹ = u₂ * u₁ by group]; simp only [mul_assoc]
    rw [← mul_assoc u₂⁻¹, hc_x₁_u₂.inv_right.symm.eq]; simp only [mul_assoc]
    rw [← mul_assoc u₂⁻¹, ← mul_assoc (u₂⁻¹ * x₂), hc3.eq]; simp only [mul_assoc]
  have hconj : blockExchange n m * (x₁ * x₂) * (blockExchange n m)⁻¹ =
      strandRev ((n + 1) + m + 1) (castAdd m (strandIncl (strandRev (n + 1) g₁))) *
        strandRev ((n + 1) + m + 1) (natAdd (n + 1) (strandRev (m + 1) g₂)) := by
    rw [show blockExchange n m * (x₁ * x₂) * (blockExchange n m)⁻¹ =
      halfTwist ((n + 1) + m + 1) * ((u₁⁻¹ * u₂⁻¹) * (x₁ * x₂) * (u₁⁻¹ * u₂⁻¹)⁻¹) *
        (halfTwist ((n + 1) + m + 1))⁻¹ by simp only [blockExchange_def, u₁, u₂, map_inv]; group,
      hinner, halfTwist_conj,
      show u₁⁻¹ * x₁ * u₁ = castAdd m (strandIncl (strandRev (n + 1) g₁)) by
        simp only [u₁, x₁, ← map_inv, ← map_mul, halfTwist_inv_conj],
      show u₂⁻¹ * x₂ * u₂ = natAdd (n + 1) (strandRev (m + 1) g₂) by
        simp only [u₂, x₂, ← map_inv, ← map_mul, halfTwist_inv_conj], map_mul]
  change congr _ (blockExchange n m * (x₁ * x₂) * (blockExchange n m)⁻¹) = _
  rw [hconj, map_mul, congr_strandRev_castAdd_strandIncl, congr_strandRev_natAdd_succ,
    strandRev_strandRev, strandRev_strandRev,
    (commute_castAdd_strandIncl_natAdd_succ g₂ g₁).symm.eq]

end BraidGroup

namespace MarkovBraid
open TauCeti.MarkovBraid TauCeti.BraidGroup BraidGroup

/-- Strand reversal of a Markov braid. -/
@[expose] def strandRev (β : MarkovBraid) : MarkovBraid :=
  ⟨β.predStrands, TauCeti.BraidGroup.strandRev (β.predStrands + 1) β.braid⟩

/-- Defining equation for `MarkovBraid.strandRev`. -/
theorem strandRev_def (β : MarkovBraid) :
    strandRev β = ⟨β.predStrands, TauCeti.BraidGroup.strandRev (β.predStrands + 1) β.braid⟩ :=
  (rfl)

/-- Strand reversal preserves `predStrands` of a Markov braid. -/
@[simp, grind =] theorem predStrands_strandRev (β : MarkovBraid) :
    (strandRev β).predStrands = β.predStrands := (rfl)

/-- The underlying braid of `strandRev β` is `BraidGroup.strandRev (β.predStrands + 1) β.braid`. -/
@[simp, grind =] theorem braid_strandRev (β : MarkovBraid) :
    (strandRev β).braid = TauCeti.BraidGroup.strandRev (β.predStrands + 1) β.braid := (rfl)

/-- Action of `MarkovBraid.strandRev` on a pair constructor `⟨n, b⟩`. -/
@[simp, grind =] theorem strandRev_mk (n : ℕ) (b : BraidGroup (n + 1)) :
    strandRev ⟨n, b⟩ = ⟨n, TauCeti.BraidGroup.strandRev (n + 1) b⟩ := (rfl)

/-- `MarkovBraid.strandRev` is an involution. -/
@[simp, grind =] theorem strandRev_strandRev (β : MarkovBraid) :
    strandRev (strandRev β) = β := by rcases β with ⟨n, b⟩; simp

/-- Transporting a Markov braid along `h : n = m` via `BraidGroup.congr` leaves it unchanged. -/
theorem congr {n m : ℕ} (h : n = m) (b : BraidGroup (n + 1)) :
    (⟨n, b⟩ : MarkovBraid) = ⟨m, BraidGroup.congr (by omega) b⟩ := by subst h; simp

/-- Strand reversal preserves Markov equivalence via conjugation by Garside's half-twist. -/
theorem markovEquiv_strandRev (β : MarkovBraid) : MarkovEquiv (strandRev β) β := by
  rcases β with ⟨n, b⟩
  simpa only [strandRev_mk, halfTwist_conj] using
    (IsMarkovMove.conj b (halfTwist (n + 1))).markovEquiv

/-- Right top stabilization with unit sign `ε : ℤˣ`. -/
theorem markovEquiv_strandIncl_mul_sigma_last_zpow {n : ℕ} (b : BraidGroup (n + 1)) (ε : ℤˣ) :
    MarkovEquiv ⟨n + 1, strandIncl b * sigma (Fin.last n) ^ (ε : ℤ)⟩ ⟨n, b⟩ := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using (IsMarkovMove.stabilize b).markovEquiv
  · simpa using (IsMarkovMove.stabilizeInv b).markovEquiv

/-- Two-sided top stabilization: `strandIncl b * σ_n^ε * strandIncl c ~_M c * b`. -/
theorem markovEquiv_strandIncl_mul_sigma_last_zpow_mul_strandIncl {n : ℕ}
    (b c : BraidGroup (n + 1)) (ε : ℤˣ) :
    MarkovEquiv ⟨n + 1, strandIncl b * sigma (Fin.last n) ^ (ε : ℤ) * strandIncl c⟩
      ⟨n, c * b⟩ := by
  have hc := (IsMarkovMove.conj
    (strandIncl b * sigma (Fin.last n) ^ (ε : ℤ) * strandIncl c) (strandIncl c)).markovEquiv
  rw [show strandIncl c * (strandIncl b * sigma (Fin.last n) ^ (ε : ℤ) * strandIncl c) *
      (strandIncl c)⁻¹ = strandIncl (c * b) * sigma (Fin.last n) ^ (ε : ℤ) by
    rw [map_mul]; group] at hc
  exact hc.symm.trans (markovEquiv_strandIncl_mul_sigma_last_zpow (c * b) ε)

/-- Left top stabilization with unit sign `ε : ℤˣ`. -/
theorem markovEquiv_sigma_last_zpow_mul_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) (ε : ℤˣ) :
    MarkovEquiv ⟨n + 1, sigma (Fin.last n) ^ (ε : ℤ) * strandIncl b⟩ ⟨n, b⟩ := by
  simpa using markovEquiv_strandIncl_mul_sigma_last_zpow_mul_strandIncl 1 b ε

/-- Right bottom stabilization transported to `BraidGroup (n + 2)`. -/
theorem markovEquiv_congr_natAdd_one_mul_sigma_zero_zpow {n : ℕ} (b : BraidGroup (n + 1))
    (ε : ℤˣ) :
    MarkovEquiv ⟨n + 1, BraidGroup.congr (by omega : 1 + n + 1 = n + 2) (natAdd 1 b) *
      sigma (0 : Fin (n + 1)) ^ (ε : ℤ)⟩ ⟨n, b⟩ := by
  have hflip := markovEquiv_strandRev
    ⟨n + 1, strandIncl (BraidGroup.strandRev (n + 1) b) * sigma (Fin.last n) ^ (ε : ℤ)⟩
  rw [strandRev_mk, map_mul, BraidGroup.strandRev_strandIncl, BraidGroup.strandRev_strandRev,
    map_zpow, BraidGroup.strandRev_sigma, Fin.rev_last] at hflip
  exact hflip.trans ((markovEquiv_strandIncl_mul_sigma_last_zpow
    (BraidGroup.strandRev (n + 1) b) ε).trans (markovEquiv_strandRev ⟨n, b⟩))

/-- Right bottom stabilization in `BraidGroup (1 + n + 1)` with unit sign `ε : ℤˣ`. -/
theorem markovEquiv_natAdd_one_mul_sigma_zero_zpow {n : ℕ} (b : BraidGroup (n + 1)) (ε : ℤˣ) :
    MarkovEquiv ⟨1 + n, natAdd 1 b * sigma (0 : Fin (1 + n)) ^ (ε : ℤ)⟩ ⟨n, b⟩ := by
  rw [MarkovBraid.congr (by omega : 1 + n = n + 1), map_mul, map_zpow,
    show BraidGroup.congr (by omega : 1 + n + 1 = n + 2) (sigma (0 : Fin (1 + n))) =
      sigma (0 : Fin (n + 1)) by rw [congr_sigma]; congr 1]
  exact markovEquiv_congr_natAdd_one_mul_sigma_zero_zpow b ε

/-- Left bottom stabilization in `BraidGroup (1 + n + 1)` with unit sign `ε : ℤˣ`. -/
theorem markovEquiv_sigma_zero_zpow_mul_natAdd_one {n : ℕ} (b : BraidGroup (n + 1)) (ε : ℤˣ) :
    MarkovEquiv ⟨1 + n, sigma (0 : Fin (1 + n)) ^ (ε : ℤ) * natAdd 1 b⟩ ⟨n, b⟩ := by
  have hc := (IsMarkovMove.conj (natAdd 1 b * sigma (0 : Fin (1 + n)) ^ (ε : ℤ))
    (sigma (0 : Fin (1 + n)) ^ (ε : ℤ))).markovEquiv
  rw [show sigma (0 : Fin (1 + n)) ^ (ε : ℤ) *
      (natAdd 1 b * sigma (0 : Fin (1 + n)) ^ (ε : ℤ)) *
      (sigma (0 : Fin (1 + n)) ^ (ε : ℤ))⁻¹ =
      sigma (0 : Fin (1 + n)) ^ (ε : ℤ) * natAdd 1 b by group] at hc
  exact hc.trans (markovEquiv_natAdd_one_mul_sigma_zero_zpow b ε)

/-- Left bottom stabilization transported to `BraidGroup (n + 2)`. -/
theorem markovEquiv_sigma_zero_zpow_mul_congr_natAdd_one {n : ℕ} (b : BraidGroup (n + 1))
    (ε : ℤˣ) :
    MarkovEquiv ⟨n + 1, sigma (0 : Fin (n + 1)) ^ (ε : ℤ) *
      BraidGroup.congr (by omega : 1 + n + 1 = n + 2) (natAdd 1 b)⟩ ⟨n, b⟩ := by
  have h := markovEquiv_sigma_zero_zpow_mul_natAdd_one b ε
  rwa [MarkovBraid.congr (by omega : 1 + n = n + 1), map_mul, map_zpow,
    show BraidGroup.congr (by omega : 1 + n + 1 = n + 2) (sigma (0 : Fin (1 + n))) =
      sigma (0 : Fin (n + 1)) by rw [congr_sigma]; congr 1] at h

/-- Disjoint union of Markov braids is commutative up to Markov equivalence. -/
theorem markovEquiv_disjointUnion_comm (β₁ β₂ : MarkovBraid) :
    MarkovEquiv (β₁.disjointUnion β₂) (β₂.disjointUnion β₁) := by
  rcases β₁ with ⟨n, b₁⟩; rcases β₂ with ⟨m, b₂⟩
  rw [disjointUnion_mk, disjointUnion_mk]
  have hc := (IsMarkovMove.conj
    (castAdd m (strandIncl b₁) * natAdd (n + 1) b₂) (blockExchange n m)).markovEquiv
  rw [MarkovBraid.congr (by omega : (n + 1) + m = (m + 1) + n)
      (blockExchange n m * (castAdd m (strandIncl b₁) * natAdd (n + 1) b₂) *
        (blockExchange n m)⁻¹), blockExchange_conj] at hc
  exact hc.symm

private theorem markovEquiv_disjointUnion_right (β₁ : MarkovBraid) {β₂ β₂' : MarkovBraid}
    (h₂ : MarkovEquiv β₂ β₂') :
    MarkovEquiv (β₁.disjointUnion β₂) (β₁.disjointUnion β₂') := by
  rcases β₁ with ⟨n, b₁⟩
  refine MarkovEquiv.induction
    (motive := fun γ δ ↦ MarkovEquiv (disjointUnion ⟨n, b₁⟩ γ) (disjointUnion ⟨n, b₁⟩ δ))
    ?_ (fun _ ↦ MarkovEquiv.refl _) (fun _ ih ↦ ih.symm)
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) h₂
  intro γ δ hm; cases hm with
  | conj b₂ c =>
    rw [disjointUnion_mk, disjointUnion_mk]
    have hc := (IsMarkovMove.conj
      (castAdd _ (strandIncl b₁) * natAdd (n + 1) b₂) (natAdd (n + 1) c)).markovEquiv
    have hcomm := commute_castAdd_strandIncl_natAdd_succ (m := _) b₁ c
    have heq : natAdd (n + 1) c * (castAdd _ (strandIncl b₁) * natAdd (n + 1) b₂) *
        (natAdd (n + 1) c)⁻¹ = castAdd _ (strandIncl b₁) * natAdd (n + 1) (c * b₂ * c⁻¹) := by
      rw [← mul_assoc (natAdd (n + 1) c), hcomm.symm.eq]; simp only [mul_assoc]
      rw [← map_inv, ← map_mul, ← map_mul]
    rwa [heq] at hc
  | @stabilize m b₂ =>
    rw [disjointUnion_mk, disjointUnion_mk]; change MarkovEquiv ⟨((n + 1) + m) + 1, _⟩ _
    rw [castAdd_succ, map_mul, natAdd_strandIncl,
      show natAdd (n + 1) (sigma (Fin.last m) : BraidGroup (m + 2)) =
        sigma (Fin.last ((n + 1) + m)) by rw [natAdd_sigma]; congr 1, ← mul_assoc, ← map_mul]
    exact (IsMarkovMove.stabilize (castAdd m (strandIncl b₁) * natAdd (n + 1) b₂)).markovEquiv
  | @stabilizeInv m b₂ =>
    rw [disjointUnion_mk, disjointUnion_mk]; change MarkovEquiv ⟨((n + 1) + m) + 1, _⟩ _
    rw [castAdd_succ, map_mul, map_inv, natAdd_strandIncl,
      show natAdd (n + 1) (sigma (Fin.last m) : BraidGroup (m + 2)) =
        sigma (Fin.last ((n + 1) + m)) by rw [natAdd_sigma]; congr 1, ← mul_assoc, ← map_mul]
    exact (IsMarkovMove.stabilizeInv (castAdd m (strandIncl b₁) * natAdd (n + 1) b₂)).markovEquiv
end MarkovBraid

/-- Disjoint union of Markov braids respects Markov equivalence in both arguments. -/
theorem MarkovEquiv.disjointUnion {β₁ β₁' β₂ β₂' : MarkovBraid}
    (h₁ : MarkovEquiv β₁ β₁') (h₂ : MarkovEquiv β₂ β₂') :
    MarkovEquiv (β₁.disjointUnion β₂) (β₁'.disjointUnion β₂') :=
  (MarkovBraid.markovEquiv_disjointUnion_right β₁ h₂).trans <|
    (MarkovBraid.markovEquiv_disjointUnion_comm β₁ β₂').trans <|
      (MarkovBraid.markovEquiv_disjointUnion_right β₂' h₁).trans
        (MarkovBraid.markovEquiv_disjointUnion_comm β₂' β₁')

namespace MarkovBraid
open TauCeti.MarkovBraid TauCeti.BraidGroup BraidGroup

/-- Disjoint union of Markov braids is strictly associative. -/
theorem disjointUnion_assoc (β₁ β₂ β₃ : MarkovBraid) :
    (β₁.disjointUnion β₂).disjointUnion β₃ = β₁.disjointUnion (β₂.disjointUnion β₃) := by
  rcases β₁ with ⟨n₁, b₁⟩; rcases β₂ with ⟨n₂, b₂⟩; rcases β₃ with ⟨n₃, b₃⟩
  have heq : ((n₁ + 1) + n₂ + 1) + n₃ + 1 = (n₁ + 1) + ((n₂ + 1) + n₃) + 1 := by omega
  have h₁ := congr_hom_ext heq
    (f := (castAdd n₃).comp (strandIncl.comp ((castAdd n₂).comp strandIncl)))
    (g := (castAdd ((n₂ + 1) + n₃)).comp strandIncl)
    (fun i ↦ by simp only [MonoidHom.comp_apply, strandIncl_sigma, castAdd_sigma, congr_sigma]
                congr 1) b₁
  have h₂ := congr_hom_ext heq (f := (castAdd n₃).comp (strandIncl.comp (natAdd (n₁ + 1))))
    (g := (natAdd (n₁ + 1)).comp ((castAdd n₃).comp strandIncl))
    (fun i ↦ by simp only [MonoidHom.comp_apply, natAdd_sigma, strandIncl_sigma, castAdd_sigma,
                  congr_sigma]; congr 1) b₂
  have h₃ := congr_hom_ext heq (f := natAdd ((n₁ + 1) + n₂ + 1))
    (g := (natAdd (n₁ + 1)).comp (natAdd (n₂ + 1)))
    (fun i ↦ by simp only [MonoidHom.comp_apply, natAdd_sigma, congr_sigma]
                congr 1; ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega) b₃
  simp only [MonoidHom.comp_apply] at h₁ h₂ h₃; simp only [disjointUnion_mk]
  rw [MarkovBraid.congr (by omega : ((n₁ + 1) + n₂ + 1) + n₃ = (n₁ + 1) + ((n₂ + 1) + n₃)),
    map_mul, map_mul, map_mul, map_mul, h₁, h₂, h₃, mul_assoc, ← map_mul (natAdd (n₁ + 1))]

/-- Orientation reversal distributes over disjoint unions of Markov braids. -/
@[simp, grind =] theorem reverse_disjointUnion (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).reverse = β₁.reverse.disjointUnion β₂.reverse := by
  rcases β₁ with ⟨n, b₁⟩; rcases β₂ with ⟨m, b₂⟩
  rw [disjointUnion_mk, reverse_mk, reverse_mk, reverse_mk, disjointUnion_mk, reverse_mul,
    reverse_castAdd, reverse_strandIncl, reverse_natAdd,
    (commute_castAdd_strandIncl_natAdd_succ (BraidGroup.reverse b₁)
      (BraidGroup.reverse b₂)).symm.eq]

/-- Top stabilization on the second factor of a connected sum preserves its Markov class. -/
theorem markovEquiv_connectedSum_stabilize_right {n m : ℕ} (b₁ : BraidGroup (n + 1))
    (b₂ : BraidGroup (m + 1)) (ε : ℤˣ) :
    MarkovEquiv ((⟨n, b₁⟩ : MarkovBraid).connectedSum
      ⟨m + 1, strandIncl b₂ * sigma (Fin.last m) ^ (ε : ℤ)⟩)
      ((⟨n, b₁⟩ : MarkovBraid).connectedSum ⟨m, b₂⟩) := by
  rw [connectedSum_mk, connectedSum_mk, castAdd_succ, map_mul, natAdd_strandIncl, map_zpow,
    show natAdd n (sigma (Fin.last m) : BraidGroup (m + 2)) = sigma (Fin.last (n + m)) by
      rw [natAdd_sigma]; congr 1, ← mul_assoc, ← map_mul]
  exact markovEquiv_strandIncl_mul_sigma_last_zpow (castAdd m b₁ * natAdd n b₂) ε

/-- Bottom stabilization on the first factor of a connected sum preserves its Markov class. -/
theorem markovEquiv_connectedSum_stabilize_left {n m : ℕ} (b₁ : BraidGroup (n + 1))
    (b₂ : BraidGroup (m + 1)) (ε : ℤˣ) :
    MarkovEquiv ((⟨1 + n, natAdd 1 b₁ * sigma (0 : Fin (1 + n)) ^ (ε : ℤ)⟩ :
      MarkovBraid).connectedSum ⟨m, b₂⟩) ((⟨n, b₁⟩ : MarkovBraid).connectedSum ⟨m, b₂⟩) := by
  have heq : (1 + n) + m + 1 = 1 + (n + m) + 1 := by omega
  have h1 := congr_hom_ext heq (f := (castAdd m).comp (natAdd 1)) (g := (natAdd 1).comp (castAdd m))
    (fun i ↦ by simp only [MonoidHom.comp_apply, natAdd_sigma, castAdd_sigma, congr_sigma]
                congr 1) b₁
  have h2 : BraidGroup.congr heq (castAdd m (sigma (0 : Fin (1 + n)))) =
      sigma (0 : Fin (1 + (n + m))) := by rw [castAdd_sigma, congr_sigma]; congr 1
  have h3 := congr_hom_ext heq (f := natAdd (1 + n)) (g := (natAdd 1).comp (natAdd n))
    (fun i ↦ by simp only [MonoidHom.comp_apply, natAdd_sigma, congr_sigma]
                congr 1; ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega) b₂
  simp only [MonoidHom.comp_apply] at h1 h3
  rw [connectedSum_mk, connectedSum_mk, MarkovBraid.congr (by omega : (1 + n) + m = 1 + (n + m)),
    map_mul, map_mul, map_mul, map_zpow, map_zpow, h1, h2, h3]
  clear h1 h2 h3
  cases n with
  | zero =>
    obtain rfl : b₁ = 1 := eq_one_of_le_one le_rfl b₁
    have hnat0 := congr_hom_ext (by omega : 0 + m + 1 = m + 1) (f := natAdd 0) (g := .id _)
      (fun i ↦ by simp only [natAdd_sigma, congr_sigma, MonoidHom.id_apply]; congr 1; ext; simp) b₂
    rw [map_one, map_one, one_mul, one_mul]
    exact (markovEquiv_sigma_zero_zpow_mul_natAdd_one (natAdd 0 b₂) ε).trans <| by
      rw [MarkovBraid.congr (by omega : 0 + m = m) (natAdd 0 b₂), hnat0, MonoidHom.id_apply]
  | succ n =>
    have hcomm : Commute (sigma (0 : Fin (1 + (n + 1 + m)))) (natAdd 1 (natAdd (n + 1) b₂)) := by
      clear heq
      induction b₂ using sigma_induction_on with
      | sigma j =>
        rw [natAdd_sigma, natAdd_sigma]; exact sigma_mul_sigma_comm (Or.inl (by simp; omega))
      | one => simp
      | mul _ _ hx hy => rw [map_mul, map_mul]; exact hx.mul_right hy
      | inv _ hx => rw [map_inv, map_inv]; exact hx.inv_right
    rw [mul_assoc (natAdd 1 (castAdd m b₁)), (hcomm.zpow_left (ε : ℤ)).eq, ← mul_assoc, ← map_mul]
    exact markovEquiv_natAdd_one_mul_sigma_zero_zpow (castAdd m b₁ * natAdd (n + 1) b₂) ε

/-- `MarkovEquiv` bundled as a `Setoid` on `MarkovBraid`. -/
@[expose] def markovSetoid : Setoid MarkovBraid := ⟨MarkovEquiv, MarkovEquiv.equivalence⟩

/-- The relation of `MarkovBraid.markovSetoid` is `MarkovEquiv`. -/
@[simp] theorem markovSetoid_r_iff {β γ : MarkovBraid} :
    markovSetoid.r β γ ↔ MarkovEquiv β γ := Iff.rfl
end MarkovBraid

/-- The quotient set `𝓜 = 𝓑 / ~_M` of Markov equivalence classes of nonempty braids. -/
@[expose] def MarkovQuotient : Type := Quotient MarkovBraid.markovSetoid

namespace MarkovBraid
/-- The canonical projection sending a Markov braid `β` to its class `[β]` in `MarkovQuotient`. -/
@[expose] def toMarkovQuotient (β : MarkovBraid) : MarkovQuotient := Quotient.mk markovSetoid β

/-- Defining equation for `MarkovBraid.toMarkovQuotient`. -/
theorem toMarkovQuotient_def (β : MarkovBraid) :
    toMarkovQuotient β = Quotient.mk markovSetoid β := (rfl)

/-- Two Markov braids have the same class in `MarkovQuotient` iff they are Markov equivalent. -/
@[simp] theorem toMarkovQuotient_eq_iff {β γ : MarkovBraid} :
    toMarkovQuotient β = toMarkovQuotient γ ↔ MarkovEquiv β γ := Quotient.eq

/-- `MarkovBraid.toMarkovQuotient` is surjective. -/
theorem toMarkovQuotient_surjective : Function.Surjective toMarkovQuotient :=
  Quotient.mk_surjective

/-- Strand reversal does not change the Markov equivalence class in `MarkovQuotient`. -/
@[simp] theorem toMarkovQuotient_strandRev (β : MarkovBraid) :
    toMarkovQuotient (strandRev β) = toMarkovQuotient β :=
  toMarkovQuotient_eq_iff.mpr (markovEquiv_strandRev β)
end MarkovBraid

namespace MarkovQuotient

/-- Disjoint union `⊔` descended to Markov equivalence classes in `MarkovQuotient`. -/
def disjointUnion : MarkovQuotient → MarkovQuotient → MarkovQuotient :=
  Quotient.lift₂ (fun β₁ β₂ ↦ MarkovBraid.toMarkovQuotient (β₁.disjointUnion β₂))
    fun _ _ _ _ h₁ h₂ ↦ MarkovBraid.toMarkovQuotient_eq_iff.mpr (MarkovEquiv.disjointUnion h₁ h₂)

/-- Defining equation for `MarkovQuotient.disjointUnion`. -/
theorem disjointUnion_def :
    disjointUnion =
      Quotient.lift₂ (fun β₁ β₂ ↦ MarkovBraid.toMarkovQuotient (β₁.disjointUnion β₂))
        fun _ _ _ _ h₁ h₂ ↦
          MarkovBraid.toMarkovQuotient_eq_iff.mpr (MarkovEquiv.disjointUnion h₁ h₂) := (rfl)

/-- Evaluating `MarkovQuotient.disjointUnion` on quotient classes of Markov braids. -/
@[simp, grind =] theorem disjointUnion_toMarkovQuotient (β₁ β₂ : MarkovBraid) :
    disjointUnion (MarkovBraid.toMarkovQuotient β₁) (MarkovBraid.toMarkovQuotient β₂) =
      MarkovBraid.toMarkovQuotient (β₁.disjointUnion β₂) := (rfl)

/-- Disjoint union on `MarkovQuotient` is associative. -/
theorem disjointUnion_assoc (x y z : MarkovQuotient) :
    disjointUnion (disjointUnion x y) z = disjointUnion x (disjointUnion y z) :=
  Quotient.inductionOn₃ x y z fun β₁ β₂ β₃ ↦
    congrArg MarkovBraid.toMarkovQuotient (MarkovBraid.disjointUnion_assoc β₁ β₂ β₃)

/-- Disjoint union on `MarkovQuotient` is commutative. -/
theorem disjointUnion_comm (x y : MarkovQuotient) :
    disjointUnion x y = disjointUnion y x :=
  Quotient.inductionOn₂ x y fun β₁ β₂ ↦
    MarkovBraid.toMarkovQuotient_eq_iff.mpr (MarkovBraid.markovEquiv_disjointUnion_comm β₁ β₂)

/-- `MarkovQuotient` forms a commutative semigroup under disjoint union. -/
instance instCommSemigroup : CommSemigroup MarkovQuotient :=
  { mul := disjointUnion, mul_assoc := disjointUnion_assoc, mul_comm := disjointUnion_comm }

/-- Multiplication on `MarkovQuotient` is `MarkovQuotient.disjointUnion`. -/
theorem mul_def (x y : MarkovQuotient) : x * y = disjointUnion x y := (rfl)

/-- Multiplying quotient classes in `MarkovQuotient` corresponds to `MarkovBraid.disjointUnion`. -/
@[simp, grind =] theorem mul_toMarkovQuotient (β₁ β₂ : MarkovBraid) :
    MarkovBraid.toMarkovQuotient β₁ * MarkovBraid.toMarkovQuotient β₂ =
      MarkovBraid.toMarkovQuotient (β₁.disjointUnion β₂) := (rfl)

/-- The closure component count descended to `MarkovQuotient`. -/
noncomputable def componentCount : MarkovQuotient → ℕ :=
  Quotient.lift TauCeti.MarkovBraid.componentCount fun _ _ h ↦ MarkovEquiv.componentCount_eq h

/-- Defining equation for `MarkovQuotient.componentCount`. -/
theorem componentCount_def :
    componentCount =
      Quotient.lift TauCeti.MarkovBraid.componentCount fun _ _ h ↦
        MarkovEquiv.componentCount_eq h := (rfl)

/-- Evaluating `MarkovQuotient.componentCount` on the quotient class of a Markov braid. -/
@[simp, grind =] theorem componentCount_toMarkovQuotient (β : MarkovBraid) :
    componentCount (MarkovBraid.toMarkovQuotient β) = β.componentCount := (rfl)

/-- Every Markov class has positive component count. -/
theorem componentCount_pos (x : MarkovQuotient) : 0 < x.componentCount :=
  Quotient.inductionOn x TauCeti.MarkovBraid.componentCount_pos

/-- Component count is additive with respect to `MarkovQuotient.disjointUnion`. -/
@[simp] theorem componentCount_disjointUnion (x y : MarkovQuotient) :
    (disjointUnion x y).componentCount = x.componentCount + y.componentCount :=
  Quotient.inductionOn₂ x y TauCeti.MarkovBraid.componentCount_disjointUnion

/-- Component count is additive with respect to semigroup multiplication on `MarkovQuotient`. -/
@[simp] theorem componentCount_mul (x y : MarkovQuotient) :
    (x * y).componentCount = x.componentCount + y.componentCount :=
  componentCount_disjointUnion x y

/-- `MarkovQuotient` is nontrivial: the unknot and two-unlink represent distinct classes. -/
instance instNontrivial : Nontrivial MarkovQuotient :=
  ⟨MarkovBraid.toMarkovQuotient ⟨0, 1⟩, MarkovBraid.toMarkovQuotient ⟨1, 1⟩, fun h ↦
    not_markovEquiv_one_of_ne Nat.zero_ne_one (MarkovBraid.toMarkovQuotient_eq_iff.mp h)⟩

/-- Mirror reflection on `MarkovQuotient`. -/
def mirror : MarkovQuotient → MarkovQuotient :=
  Quotient.lift (fun β ↦ MarkovBraid.toMarkovQuotient β.mirror)
    fun _ _ h ↦ MarkovBraid.toMarkovQuotient_eq_iff.mpr (MarkovEquiv.mirror h)

/-- Defining equation for `MarkovQuotient.mirror`. -/
theorem mirror_def :
    mirror = Quotient.lift (fun β ↦ MarkovBraid.toMarkovQuotient β.mirror)
      fun _ _ h ↦ MarkovBraid.toMarkovQuotient_eq_iff.mpr (MarkovEquiv.mirror h) := (rfl)

/-- Evaluating `MarkovQuotient.mirror` on the quotient class of a Markov braid. -/
@[simp, grind =] theorem mirror_toMarkovQuotient (β : MarkovBraid) :
    mirror (MarkovBraid.toMarkovQuotient β) = MarkovBraid.toMarkovQuotient β.mirror := (rfl)

/-- `MarkovQuotient.mirror` is an involution. -/
@[simp, grind =] theorem mirror_mirror (x : MarkovQuotient) : x.mirror.mirror = x :=
  Quotient.inductionOn x fun β ↦ by
    change mirror (mirror (MarkovBraid.toMarkovQuotient β)) = MarkovBraid.toMarkovQuotient β; simp

/-- `MarkovQuotient.mirror` distributes over semigroup multiplication. -/
@[simp] theorem mirror_mul (x y : MarkovQuotient) : (x * y).mirror = x.mirror * y.mirror :=
  Quotient.inductionOn₂ x y fun β₁ β₂ ↦ by
    change mirror (MarkovBraid.toMarkovQuotient β₁ * MarkovBraid.toMarkovQuotient β₂) =
      mirror (MarkovBraid.toMarkovQuotient β₁) * mirror (MarkovBraid.toMarkovQuotient β₂); simp

/-- Mirror reflection bundled as an involutive semigroup automorphism of `MarkovQuotient`. -/
def mirrorMulAut : MulAut MarkovQuotient :=
  { toFun := mirror, invFun := mirror, left_inv := mirror_mirror, right_inv := mirror_mirror,
    map_mul' := mirror_mul }

/-- Application of `MarkovQuotient.mirrorMulAut` agrees with `MarkovQuotient.mirror`. -/
@[simp, grind =] theorem mirrorMulAut_apply (x : MarkovQuotient) : mirrorMulAut x = x.mirror :=
  (rfl)

/-- `MarkovQuotient.mirrorMulAut` is self-inverse. -/
@[simp, grind =] theorem mirrorMulAut_symm : mirrorMulAut.symm = mirrorMulAut :=
  MulEquiv.ext fun _ ↦ rfl

/-- Orientation reversal on `MarkovQuotient`. -/
def reverse : MarkovQuotient → MarkovQuotient :=
  Quotient.lift (fun β ↦ MarkovBraid.toMarkovQuotient β.reverse)
    fun _ _ h ↦ MarkovBraid.toMarkovQuotient_eq_iff.mpr (MarkovEquiv.reverse h)

/-- Defining equation for `MarkovQuotient.reverse`. -/
theorem reverse_def :
    reverse = Quotient.lift (fun β ↦ MarkovBraid.toMarkovQuotient β.reverse)
      fun _ _ h ↦ MarkovBraid.toMarkovQuotient_eq_iff.mpr (MarkovEquiv.reverse h) := (rfl)

/-- Evaluating `MarkovQuotient.reverse` on the quotient class of a Markov braid. -/
@[simp, grind =] theorem reverse_toMarkovQuotient (β : MarkovBraid) :
    reverse (MarkovBraid.toMarkovQuotient β) = MarkovBraid.toMarkovQuotient β.reverse := (rfl)

/-- `MarkovQuotient.reverse` is an involution. -/
@[simp, grind =] theorem reverse_reverse (x : MarkovQuotient) : x.reverse.reverse = x :=
  Quotient.inductionOn x fun β ↦ by
    change reverse (reverse (MarkovBraid.toMarkovQuotient β)) = MarkovBraid.toMarkovQuotient β
    simp

/-- `MarkovQuotient.reverse` distributes over semigroup multiplication. -/
@[simp] theorem reverse_mul (x y : MarkovQuotient) : (x * y).reverse = x.reverse * y.reverse :=
  Quotient.inductionOn₂ x y fun β₁ β₂ ↦ by
    change reverse (MarkovBraid.toMarkovQuotient β₁ * MarkovBraid.toMarkovQuotient β₂) =
      reverse (MarkovBraid.toMarkovQuotient β₁) * reverse (MarkovBraid.toMarkovQuotient β₂); simp

/-- Orientation reversal bundled as an involutive semigroup automorphism of `MarkovQuotient`. -/
def reverseMulAut : MulAut MarkovQuotient :=
  { toFun := reverse, invFun := reverse, left_inv := reverse_reverse, right_inv := reverse_reverse,
    map_mul' := reverse_mul }

/-- Application of `MarkovQuotient.reverseMulAut` agrees with `MarkovQuotient.reverse`. -/
@[simp, grind =] theorem reverseMulAut_apply (x : MarkovQuotient) : reverseMulAut x = x.reverse :=
  (rfl)

/-- `MarkovQuotient.reverseMulAut` is self-inverse. -/
@[simp, grind =] theorem reverseMulAut_symm : reverseMulAut.symm = reverseMulAut :=
  MulEquiv.ext fun _ ↦ rfl

end MarkovQuotient
end PaperLib
