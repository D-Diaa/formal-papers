module

public import TauCeti.RepresentationTheory.LSPath.Word

import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.RepresentationTheory.LSPath.Concatenation
import TauCeti.RepresentationTheory.LSPath.Lower

/-!
# Strict Falling Window and Raising Operator Stability on Lakshmibai–Seshadri Paths

Let `P : RootPairing ι ℤ M N` be a finite reduced integral root pairing with base `b` and dominant
shape `λ ∈ dominantChamber P b`. Whenever the simple-coroot running height along a realized
Lakshmibai–Seshadri path attains a minimum `h ≤ -1`, the path crosses `h + 1` for the last time
before its first minimizer along a single strictly falling piece
(`PaperLib.LSPath.exists_raise_toPLPath_eq`). Reflecting that piece in the simple reflection `sᵢ`
preserves the Lakshmibai–Seshadri chain conditions, without any root-spanning assumption
(`PaperLib.LSPath.exists_toPLPath_eq_of_raise_eq_some`), and hence arbitrary words of lowering and
raising operators preserve the class of Lakshmibai–Seshadri paths
(`PaperLib.LSPath.exists_toPLPath_eq_of_lowerWord_eq_some`,
`PaperLib.LSPath.exists_toPLPath_eq_of_raiseWord_eq_some`).

## Main results

- `PaperLib.LSPath.exists_raise_toPLPath_eq`.
- `PaperLib.LSPath.exists_toPLPath_eq_of_raise_eq_some`.
- `PaperLib.LSPath.exists_toPLPath_eq_of_lowerWord_eq_some`.
- `PaperLib.LSPath.exists_toPLPath_eq_of_raiseWord_eq_some`.

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. (2) 142 (1995),
  499–525, DOI: 10.2307/2118553.
* P. Littelmann, *A Littlewood–Richardson rule for symmetrizable Kac–Moody algebras*, Invent. Math.
  116 (1994), 329–346, DOI: 10.1007/bf01231564.
-/

public section

open TauCeti TauCeti.LSPath RootPairing

namespace PaperLib.LSPath

/-! ### 1. Strict falling window for the raising operator -/

section FallingWindow

private theorem raise_ofSegments_eq_of_strictly_falling {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] (F : Module.Dual 𝕜 V) (x : V)
    {l : List V} {j₀ k₁ : ℕ} (hj₀k₁ : j₀ < k₁) (hk₁ : k₁ ≤ l.length) {θ : 𝕜}
    (hmin : F (l.take k₁).sum = PLPath.listMinHeight F l)
    (hfall : ∀ j, j₀ ≤ j → j < k₁ → F (l.take (j + 1)).sum < F (l.take j).sum)
    (hθ : F (l.take j₀).sum + θ * F l[j₀] = PLPath.listMinHeight F l + 1)
    (hcut : F (l.take (j₀ + 1)).sum ≤ PLPath.listMinHeight F l + 1)
    (hbefore : ∀ j, j ≤ j₀ → PLPath.listMinHeight F l + 1 ≤ F (l.take j).sum) :
    PLPath.raise F x (PLPath.ofSegments 𝕜 l) = some (PLPath.ofSegments 𝕜
      (l.take j₀ ++ θ • l[j₀] ::
        ([(1 - θ) • l[j₀]] ++ (l.take k₁).drop (j₀ + 1)).map (Module.preReflection x F) ++
        l.drop k₁)) := by
  set R := (l.map Neg.neg).reverse with hR_def
  have hlen : R.length = l.length := by simp [R]
  have htakeR : ∀ m ≤ l.length, F (R.take m).sum =
      F (l.take (l.length - m)).sum - F l.sum := fun m _ ↦ by
    have hsplit : F l.sum = F (l.take (l.length - m)).sum + F (l.drop (l.length - m)).sum := by
      conv_lhs => rw [← List.take_append_drop (l.length - m) l, List.sum_append, map_add]
    have hR : R.take m = ((l.drop (l.length - m)).map Neg.neg).reverse := by
      simp only [R, List.take_reverse, List.length_map, List.map_drop]
    rw [hR, ← List.sum_neg_reverse, map_neg, hsplit]; abel
  have hminR : PLPath.listMinHeight F R = PLPath.listMinHeight F l - F l.sum :=
    PLPath.listMinHeight_reverse_map_neg l
  have hgetR : R[l.length - j₀ - 1]'(by omega) = -l[j₀]'(by omega) := by
    simp only [R, List.getElem_reverse, List.length_map, List.getElem_map]; congr 2; omega
  rw [PLPath.raise_def, PLPath.reverse_ofSegments, ← hR_def,
    PLPath.lower_ofSegments_eq_of_strictly_rising
      (k₀ := l.length - k₁) (k₁ := l.length - j₀) (θ := 1 - θ) (by omega) (by omega)]
  · simp only [Option.map_some, PLPath.reverse_ofSegments]
    congr 2
    have hp1 : R.take (l.length - k₁) = ((l.drop k₁).map Neg.neg).reverse := by
      simp only [R, List.take_reverse, List.length_map, List.map_drop]
      rw [show l.length - (l.length - k₁) = k₁ by omega]
    have hp2 : (R.take (l.length - j₀ - 1)).drop (l.length - k₁) =
        (((l.take k₁).drop (j₀ + 1)).map Neg.neg).reverse := by
      simp only [R, List.take_reverse, List.drop_reverse, List.length_map,
        List.map_drop, List.map_take, List.length_drop]
      congr 2
      rw [List.drop_take,
        show l.length - (l.length - (l.length - j₀ - 1)) - (l.length - k₁) =
          k₁ - (j₀ + 1) by omega,
        show l.length - (l.length - j₀ - 1) = j₀ + 1 by omega]
    have hp3 : R.drop (l.length - j₀) = ((l.take j₀).map Neg.neg).reverse := by
      simp only [R, List.drop_reverse, List.length_map, List.map_take]
      rw [show l.length - (l.length - j₀) = j₀ by omega]
    rw [hp1, hp2, hgetR, hp3]
    simp [List.map_reverse, List.map_map, Function.comp_def, smul_neg, map_neg, sub_sub_cancel,
      List.append_assoc]
  · rw [htakeR _ (by omega), show l.length - (l.length - k₁) = k₁ by omega, hmin, hminR]
  · intro j hj1 hj2
    rw [htakeR _ (by omega), htakeR _ (by omega)]
    have hstep := hfall (l.length - j - 1) (by omega) (by omega)
    rw [show l.length - j - 1 + 1 = l.length - j by omega] at hstep
    rw [show l.length - (j + 1) = l.length - j - 1 by omega]; linarith
  · rw [htakeR _ (by omega), hgetR, hminR,
      show l.length - (l.length - j₀ - 1) = j₀ + 1 by omega,
      List.sum_take_succ _ _ (by omega), map_add, map_neg]; linarith
  · rw [htakeR _ (by omega), hminR, show l.length - (l.length - j₀ - 1) = j₀ + 1 by omega]
    linarith
  · intro j hj
    have htake_eq : R.take (min j l.length) = R.take j := by simp [hlen]
    rw [← htake_eq, htakeR (min j l.length) (Nat.min_le_right _ _), hminR]
    linarith [hbefore (l.length - min j l.length) (by omega)]

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}

private theorem exists_strictly_falling_of_isAChain
    (hlam : lam ∈ P.dominantChamber b) {s : ℕ} {τ : ℕ → P.weylGroup} {t : ℕ → ℚ} (ht : t 0 = 0)
    (hchain : ∀ k, k + 1 < s → ∃ C : (weylCoxeterSystem P b).MinimalCosetRepChain
      (P.wallIndices b lam), C.head.1 = τ k ∧ C.last.1 = τ (k + 1) ∧ IsAChain (t (k + 1)) lam C)
    (hmono : ∀ k < s, t k < t (k + 1)) (hs : ∃ z : ℤ, t s = z) (i : b.support)
    (hneg : ∃ j ≤ s,
      ∑ k ∈ Finset.range j, (t (k + 1) - t k) * (P.coroot' i (τ k • lam) : ℚ) ≤ -1) :
    ∃ j₀ k₁, j₀ < k₁ ∧ k₁ ≤ s ∧
      IsLeast ((fun j ↦ ∑ k ∈ Finset.range j, (t (k + 1) - t k) *
        (P.coroot' i (τ k • lam) : ℚ)) '' Set.Iic s)
        (∑ k ∈ Finset.range k₁, (t (k + 1) - t k) * (P.coroot' i (τ k • lam) : ℚ)) ∧
      (∀ j, j₀ ≤ j → j < k₁ →
        ∑ k ∈ Finset.range (j + 1), (t (k + 1) - t k) * (P.coroot' i (τ k • lam) : ℚ) <
          ∑ k ∈ Finset.range j, (t (k + 1) - t k) * (P.coroot' i (τ k • lam) : ℚ) ∧
        ∑ k ∈ Finset.range (j + 1), (t (k + 1) - t k) * (P.coroot' i (τ k • lam) : ℚ) <
          ∑ k ∈ Finset.range k₁, (t (k + 1) - t k) * (P.coroot' i (τ k • lam) : ℚ) + 1) ∧
      ∀ j ≤ j₀,
        ∑ k ∈ Finset.range k₁, (t (k + 1) - t k) * (P.coroot' i (τ k • lam) : ℚ) + 1 ≤
          ∑ k ∈ Finset.range j, (t (k + 1) - t k) * (P.coroot' i (τ k • lam) : ℚ) := by
  set H : ℕ → ℚ := fun j ↦ ∑ k ∈ Finset.range j, (t (k + 1) - t k) * (P.coroot' i (τ k • lam) : ℚ)
  obtain ⟨z, hz⟩ := exists_isLeast_sum_coroot'_eq_intCast_of_isAChain hlam ht hchain hmono hs i
  have hex_min : ∃ k, k ≤ s ∧ H k = z := let ⟨k, hk, hkz⟩ := hz.1; ⟨k, hk, hkz⟩
  classical
  obtain ⟨hk₁s, hk₁z⟩ := Nat.find_spec hex_min
  set k₁ := Nat.find hex_min
  have habove_before : ∀ j < k₁, (z : ℚ) < H j := fun j hjk₁ ↦
    lt_of_le_of_ne (hz.2 ⟨j, hjk₁.le.trans hk₁s, rfl⟩) fun heq ↦
      Nat.find_min hex_min hjk₁ ⟨hjk₁.le.trans hk₁s, heq.symm⟩
  have hz_le : (z : ℚ) ≤ -1 := let ⟨j, hj, hjs⟩ := hneg; (hz.2 ⟨j, hj, rfl⟩).trans hjs
  have hH0 : H 0 = 0 := by simp [H]
  have hk₁pos : 0 < k₁ := by
    by_contra hk0; have hk0' : k₁ = 0 := by omega
    rw [hk0', hH0] at hk₁z; linarith
  have hlocal_int : ∀ m, 0 < m → m < s → H m < H (m - 1) → H m ≤ H (m + 1) →
      ∃ n : ℤ, H m = n := by
    intro m hm0 hms hdec hinc
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm0.ne'
    simp only [Nat.add_sub_cancel, H, Finset.sum_range_succ] at hdec hinc
    have hneg_slope : P.coroot' i (τ m' • lam) < 0 := by
      have := hmono m' (by omega)
      by_contra! hnn
      linarith [mul_nonneg (by linarith : 0 ≤ t (m' + 1) - t m')
        (by exact_mod_cast hnn : (0 : ℚ) ≤ P.coroot' i (τ m' • lam))]
    have hnonneg_slope : 0 ≤ P.coroot' i (τ (m' + 1) • lam) := by
      have := hmono (m' + 1) hms
      by_contra! hn
      linarith [mul_neg_of_pos_of_neg (by linarith : 0 < t (m' + 1 + 1) - t (m' + 1))
        (by exact_mod_cast hn : (P.coroot' i (τ (m' + 1) • lam) : ℚ) < 0)]
    exact exists_sum_coroot'_eq_intCast_of_isAChain hlam ht hchain i hms hneg_slope hnonneg_slope
  let S := (Finset.range k₁).filter fun j ↦ (z : ℚ) + 1 ≤ H j
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₁pos, by linarith⟩
  let j₀ := S.max' ⟨0, h0S⟩
  have hj₀_mem := Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)
  have hj₀k₁ : j₀ < k₁ := Finset.mem_range.mp hj₀_mem.1
  have hj₀_ge : (z : ℚ) + 1 ≤ H j₀ := hj₀_mem.2
  have hbelow_after : ∀ j, j₀ < j → j ≤ k₁ → H j < (z : ℚ) + 1 := fun j hjj₀ hjk₁ ↦ by
    rcases hjk₁.eq_or_lt with rfl | hjk₁
    · linarith
    · by_contra! hge
      exact hjj₀.not_ge (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk₁, hge⟩))
  have hmin_prefix : ∀ c < k₁, (z : ℚ) + 1 ≤ H c → ∀ j ≤ c, (z : ℚ) + 1 ≤ H j := by
    intro c hck₁ hc j hjc
    obtain ⟨n, hn, hmin_n⟩ := (Finset.Iic c).exists_min_image H ⟨0, by simp⟩
    have hex_n : ∃ m, m ≤ c ∧ H m = H n := ⟨n, Finset.mem_Iic.mp hn, rfl⟩
    obtain ⟨hmc, hmn⟩ := Nat.find_spec hex_n
    set m := Nat.find hex_n
    suffices (z : ℚ) + 1 ≤ H m from this.trans (hmn.trans_le (hmin_n j (Finset.mem_Iic.mpr hjc)))
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · rw [hm0, hH0]; linarith
    rcases hmc.eq_or_lt with hmc' | hmc'
    · rw [hmc']; exact hc
    have hdec : H m < H (m - 1) := lt_of_not_ge fun hge ↦
      Nat.find_min hex_n (by omega : m - 1 < m)
        ⟨by omega, le_antisymm (hge.trans hmn.le) (hmin_n (m - 1) (Finset.mem_Iic.mpr (by omega)))⟩
    have hinc : H m ≤ H (m + 1) := hmn.trans_le (hmin_n (m + 1) (Finset.mem_Iic.mpr (by omega)))
    obtain ⟨z', hz'⟩ := hlocal_int m hm0 (hmc'.trans (hck₁.trans_le hk₁s)) hdec hinc
    have hgt : z < z' := by exact_mod_cast (hz' ▸ habove_before m (hmc'.trans hck₁))
    have : (z : ℚ) + 1 ≤ z' := by exact_mod_cast hgt
    linarith
  have hfall : ∀ j, j₀ ≤ j → j < k₁ → H (j + 1) < H j := by
    intro j hj₀j hjk₁
    by_contra! hge
    rcases hj₀j.eq_or_lt with rfl | hj₀j
    · linarith [hbelow_after (j₀ + 1) (by omega) (by omega)]
    obtain ⟨n, hn, hmin_n⟩ := (Finset.Icc j₀ j).exists_min_image H ⟨j, by simp [hj₀j.le]⟩
    have hex_n : ∃ m, j₀ ≤ m ∧ m ≤ j ∧ H m = H n :=
      ⟨n, (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2, rfl⟩
    obtain ⟨hj₀m, hmj, hmn⟩ := Nat.find_spec hex_n
    set m := Nat.find hex_n
    have hmj_val : H m ≤ H j := hmn.trans_le (hmin_n j (Finset.mem_Icc.mpr ⟨hj₀j.le, le_rfl⟩))
    have hj_lt : H j < (z : ℚ) + 1 := hbelow_after j hj₀j hjk₁.le
    have hm_gt_j₀ : j₀ < m := lt_of_le_of_ne hj₀m fun heq ↦ by rw [← heq] at hmj_val; linarith
    have hdec : H m < H (m - 1) := lt_of_not_ge fun hle ↦
      Nat.find_min hex_n (by omega : m - 1 < m)
        ⟨by omega, by omega, le_antisymm (hle.trans hmn.le)
          (hmin_n (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))⟩
    have hinc : H m ≤ H (m + 1) := by
      rcases hmj.lt_or_eq with hlt | heq
      · exact hmn.trans_le (hmin_n (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      · rw [heq]; exact hge
    obtain ⟨z', hz'⟩ := hlocal_int m (by omega) (hmj.trans_lt (hjk₁.trans_le hk₁s)) hdec hinc
    have hgt : z < z' := by exact_mod_cast (hz' ▸ habove_before m (hmj.trans_lt hjk₁))
    have hlt : z' < z + 1 := by exact_mod_cast (hz' ▸ (hmj_val.trans_lt hj_lt))
    omega
  refine ⟨j₀, k₁, hj₀k₁, hk₁s, ⟨⟨k₁, hk₁s, rfl⟩, fun y hy ↦ hk₁z.le.trans (hz.2 hy)⟩,
    fun j hj₀j hjk₁ ↦ ⟨hfall j hj₀j hjk₁, ?_⟩, fun j hjj₀ ↦ ?_⟩
  · change H (j + 1) < H k₁ + 1; rw [hk₁z]; exact hbelow_after (j + 1) (by omega) (by omega)
  · change H k₁ + 1 ≤ H j; rw [hk₁z]; exact hmin_prefix j₀ hj₀k₁ hj₀_ge j hjj₀

section RealizedFalling

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V]

/-- **Littelmann's raising operator on an LS path reflects one strictly falling piece.** Let `π` be
an LS path of dominant shape `λ`, realized in `V` by `f`, and let `F` be a form on `V` inducing the
simple coroot pairing `⟨-, αᵢ^∨⟩`, with minimal height `h ≤ -1` along the path. Write
`[v₀, …, v_l]` for the segments `vⱼ = (a_{j+1} - a_j) f (τⱼ λ)` of its distinguished presentation.
For any `x : V`, there are a segment `j₀`, a vertex `k₁` with `j₀ < k₁ ≤ l + 1`, and a fraction
`0 ≤ θ < 1` such that:

* the height is at least `h + 1` at every vertex up to `j₀`, reaches `h + 1` after the fraction `θ`
  of `v_{j₀}`, falls strictly along `v_{j₀}, …, v_{k₁ - 1}` down to `h` at the vertex `k₁`, and
  stays strictly above `h` at all earlier vertices;
* the raising operator `e_x` keeps `v₀, …, v_{j₀ - 1}, θ v_{j₀}`, reflects `(1 - θ) v_{j₀},
  v_{j₀ + 1}, …, v_{k₁ - 1}` by `Module.preReflection x F`, and keeps `v_{k₁}, …, v_l`. -/
theorem exists_raise_toPLPath_eq (π : LSPath P b lam) (hlam : lam ∈ P.dominantChamber b)
    (f : M →+ V) (i : b.support) (F : Module.Dual 𝕜 V)
    (hF : ∀ m, F (f m) = (P.coroot' i m : 𝕜)) (x : V)
    (h : (π.toPLPath 𝕜 f).minHeight F ≤ -1) :
    ∃ (j₀ : Fin (π.length + 1)) (k₁ : ℕ) (θ : 𝕜), (j₀ : ℕ) < k₁ ∧ k₁ ≤ π.length + 1 ∧
      0 ≤ θ ∧ θ < 1 ∧
      F (((π.timed 𝕜 f).map Prod.snd).take k₁).sum = (π.toPLPath 𝕜 f).minHeight F ∧
      (∀ j < k₁, (π.toPLPath 𝕜 f).minHeight F <
        F (((π.timed 𝕜 f).map Prod.snd).take j).sum) ∧
      (∀ j, (j₀ : ℕ) ≤ j → j < k₁ →
        F (((π.timed 𝕜 f).map Prod.snd).take (j + 1)).sum <
          F (((π.timed 𝕜 f).map Prod.snd).take j).sum) ∧
      F (((π.timed 𝕜 f).map Prod.snd).take j₀).sum +
          θ * F ((π.duration j₀ : 𝕜) • f ((π.dir j₀).1 • lam)) =
        (π.toPLPath 𝕜 f).minHeight F + 1 ∧
      (∀ j ≤ (j₀ : ℕ), (π.toPLPath 𝕜 f).minHeight F + 1 ≤
        F (((π.timed 𝕜 f).map Prod.snd).take j).sum) ∧
      PLPath.raise F x (π.toPLPath 𝕜 f) = some (PLPath.ofSegments 𝕜
        (((π.timed 𝕜 f).map Prod.snd).take j₀ ++
          (θ * π.duration j₀) • f ((π.dir j₀).1 • lam) ::
            ([((1 - θ) * π.duration j₀) • f ((π.dir j₀).1 • lam)] ++
              (((π.timed 𝕜 f).map Prod.snd).take k₁).drop (j₀ + 1)).map
                (Module.preReflection x F) ++
          ((π.timed 𝕜 f).map Prod.snd).drop k₁)) := by
  have := P.flip_isReduced
  set L := (π.timed 𝕜 f).map Prod.snd with hL
  set s := π.length + 1
  have hlen : L.length = s := by simp only [L, s, List.length_map, timed_def, List.length_ofFn]
  set natDir : ℕ → P.weylGroup := fun k ↦ (π.dir ⟨min k π.length, by omega⟩).1
  set natTime : ℕ → ℚ := fun k ↦ π.time ⟨min k (π.length + 1), by omega⟩
  have ht0 : natTime 0 = 0 := π.time_zero
  have hts : natTime s = 1 := by simpa only [natTime, s, min_self, Fin.last] using π.time_last
  have hmono : ∀ k < s, natTime k < natTime (k + 1) := fun k hk ↦
    π.strictMono_time (by
      simp only [Fin.mk_lt_mk, min_eq_left (by omega : k ≤ π.length + 1),
        min_eq_left (by omega : k + 1 ≤ π.length + 1)]; omega)
  have hchain : ∀ k, k + 1 < s → ∃ C : (weylCoxeterSystem P b).MinimalCosetRepChain
      (P.wallIndices b lam), C.head.1 = natDir k ∧ C.last.1 = natDir (k + 1) ∧
        IsAChain (natTime (k + 1)) lam C := fun k hk ↦ by
    obtain ⟨C, hhead, hlast, hC⟩ := π.exists_isAChain ⟨k, by omega⟩
    exact ⟨C,
      by simpa [natDir, min_eq_left (by omega : k ≤ π.length)] using congrArg Subtype.val hhead,
      by simpa [natDir, min_eq_left (by omega : k + 1 ≤ π.length)] using congrArg Subtype.val hlast,
      by simpa [natTime, min_eq_left (by omega : k + 1 ≤ π.length + 1)] using hC⟩
  set H : ℕ → ℚ := fun j ↦ ∑ k ∈ Finset.range j, (natTime (k + 1) - natTime k) *
    (P.coroot' i (natDir k • lam) : ℚ)
  have hHF' : ∀ k ≤ s, F (L.take k).sum = (H k : 𝕜) := by
    intro k hk
    induction k with
    | zero => simp [H]
    | succ k ih =>
      rw [List.sum_take_succ _ _ (by omega), map_add, ih (by omega)]
      simp only [H, Finset.sum_range_succ, Rat.cast_add]
      congr 1
      simp only [L, timed_def, List.getElem_map, List.getElem_ofFn, map_smul, smul_eq_mul, hF,
        duration_def, natTime, natDir, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Fin.succ_mk,
        Fin.castSucc_mk, min_eq_left (by omega : k ≤ π.length),
        min_eq_left (by omega : k ≤ π.length + 1), min_eq_left (by omega : k + 1 ≤ π.length + 1)]
  have hHF : ∀ k, F (L.take k).sum = (H (min k s) : 𝕜) := fun k ↦ by
    rw [← hHF' (min k s) (Nat.min_le_right _ _)]; congr 2
    simpa only [hlen] using List.take_eq_take_min (l := L) (i := k)
  have hneg : ∃ j ≤ s, H j ≤ -1 := by
    obtain ⟨k, hk⟩ := PLPath.exists_listMinHeight_eq (f := F) L
    refine ⟨min k s, Nat.min_le_right k s, ?_⟩
    have h' : (H (min k s) : 𝕜) ≤ (-1 : ℚ) := by
      rw [toPLPath_def, PLPath.minHeight_ofSegments, ← hL, hk, hHF] at h; simpa using h
    exact_mod_cast h'
  obtain ⟨j₀_nat, k₁, hj₀k₁, hk₁s, hleast, hfall, hbefore⟩ :=
    exists_strictly_falling_of_isAChain hlam ht0 hchain hmono ⟨1, by simp [hts]⟩ i hneg
  have hstrict_above : ∀ j < k₁, H k₁ < H j := fun j hjk₁ ↦ by
    rcases le_or_gt j j₀_nat with hjj₀ | hjj₀
    · linarith [hbefore j hjj₀]
    · have hdec2 : ∀ m, j + 1 + m ≤ k₁ → H (j + 1 + m) ≤ H (j + 1) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          exact fun _ ↦ (hfall (j + 1 + m) (by omega) (by omega)).1.le.trans (ih (by omega))
      have h3 := hdec2 (k₁ - (j + 1)) (by omega)
      rw [show j + 1 + (k₁ - (j + 1)) = k₁ by omega] at h3
      linarith [(hfall j (by omega) hjk₁).1]
  have hmin : (π.toPLPath 𝕜 f).minHeight F = (H k₁ : 𝕜) := by
    rw [toPLPath_def, PLPath.minHeight_ofSegments, ← hL]
    refine le_antisymm ?_ ?_
    · have hb := PLPath.listMinHeight_le_apply_sum_take (f := F) L k₁; rwa [hHF' k₁ hk₁s] at hb
    · obtain ⟨k, hk⟩ := PLPath.exists_listMinHeight_eq (f := F) L
      rw [hk, hHF]; exact_mod_cast hleast.2 ⟨min k s, Nat.min_le_right k s, rfl⟩
  set j₀ : Fin s := ⟨j₀_nat, by omega⟩
  have hseg_j₀ : F ((π.duration j₀ : 𝕜) • f ((π.dir j₀).1 • lam)) =
      ((H (j₀_nat + 1) - H j₀_nat : ℚ) : 𝕜) := by
    rw [Rat.cast_sub, ← hHF' (j₀_nat + 1) (by omega), ← hHF' j₀_nat (by omega),
      List.sum_take_succ _ _ (by omega), map_add, add_sub_cancel_left]
    simp only [L, timed_def, List.getElem_map, List.getElem_ofFn, j₀]
  have hslope : H (j₀_nat + 1) - H j₀_nat < 0 := by linarith [(hfall j₀_nat le_rfl hj₀k₁).1]
  have hHj₀1_lt : H (j₀_nat + 1) < H k₁ + 1 := (hfall j₀_nat le_rfl hj₀k₁).2
  set θ : 𝕜 := (((H k₁ + 1 - H j₀_nat) / (H (j₀_nat + 1) - H j₀_nat) : ℚ) : 𝕜) with hθ_def
  have hθ_nonneg : 0 ≤ θ := by
    rw [hθ_def, Rat.cast_nonneg]
    exact div_nonneg_of_nonpos (by linarith [hbefore j₀_nat le_rfl]) hslope.le
  have hθ_lt_one : θ < 1 := by
    rw [hθ_def]; exact_mod_cast ((div_lt_one_of_neg hslope).mpr (by linarith))
  have hθeq : F (L.take j₀).sum + θ * F ((π.duration j₀ : 𝕜) • f ((π.dir j₀).1 • lam)) =
      (π.toPLPath 𝕜 f).minHeight F + 1 := by
    rw [hseg_j₀, show (j₀ : ℕ) = j₀_nat from rfl, hHF' j₀_nat (by omega), hmin, hθ_def,
      ← Rat.cast_mul, div_mul_cancel₀ _ hslope.ne]
    push_cast; ring
  have hseg' : L[j₀_nat]'(by omega) = (π.duration j₀ : 𝕜) • f ((π.dir j₀).1 • lam) := by
    simp only [L, timed_def, List.getElem_map, List.getElem_ofFn, j₀]
  have hmin' : PLPath.listMinHeight F L = (H k₁ : 𝕜) := by
    rw [← hmin, toPLPath_def, PLPath.minHeight_ofSegments]
  have hfall_F : ∀ j, j₀_nat ≤ j → j < k₁ → F (L.take (j + 1)).sum < F (L.take j).sum :=
    fun j hj₀j hjk₁ ↦ by
      rw [hHF' (j + 1) (by omega), hHF' j (by omega), Rat.cast_lt]
      exact (hfall j hj₀j hjk₁).1
  refine ⟨j₀, k₁, θ, hj₀k₁, hk₁s, hθ_nonneg, hθ_lt_one, by rw [hHF' k₁ hk₁s, hmin],
    fun j hjk₁ ↦ by rw [hHF' j (by omega), hmin, Rat.cast_lt]; exact hstrict_above j hjk₁,
    hfall_F, hθeq,
    fun j hjj₀ ↦ by rw [hHF' j (by omega), hmin]; exact_mod_cast hbefore j hjj₀, ?_⟩
  rw [toPLPath_def, ← hL, raise_ofSegments_eq_of_strictly_falling F x hj₀k₁ (by omega)
    (θ := θ) (by rw [hmin', hHF' k₁ hk₁s]) hfall_F (by rw [hmin', ← hmin, hseg']; exact hθeq)
    (by rw [hmin', hHF' (j₀_nat + 1) (by omega)]; exact_mod_cast hHj₀1_lt.le)
    (fun j hjj₀ ↦ by rw [hmin', hHF' j (by omega)]; exact_mod_cast hbefore j hjj₀)]
  simp only [hseg', smul_smul, j₀]

end RealizedFalling

/-! ### 2. Linked-list reflection on the negative side and raising stability -/

private theorem Linked.mapIdx_simple_mul_of_neg
    (hlam : lam ∈ P.dominantChamber b) {t : ℚ}
    {l : List (P.weylGroup × ℚ)} (hl : Linked P b lam t l)
    (hmin : ∀ p ∈ l, (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) p.1)
    (i : b.support) {j₀ k₁ : ℕ} (hj₀ : j₀ + 1 < l.length)
    (hneg : ∀ k (hk : k < l.length), j₀ < k → k ≤ k₁ → P.coroot' i (l[k].1 • lam) < 0)
    (hint : ∀ k (hk : k < l.length), j₀ + 1 < k → k ≤ k₁ →
      ¬∃ z : ℤ, (t + ((l.take k).map Prod.snd).sum) * P.coroot' i (l[k].1 • lam) = z)
    (hright : ∀ k (hk : k < l.length), k = k₁ + 1 → 0 ≤ P.coroot' i (l[k].1 • lam))
    (hcut : l[j₀ + 1].1 = l[j₀].1)
    (hcutint : ∃ z : ℤ,
      (t + ((l.take (j₀ + 1)).map Prod.snd).sum) * P.coroot' i (l[j₀].1 • lam) = z) :
    Linked P b lam t (l.mapIdx fun k p ↦
      if j₀ + 1 ≤ k ∧ k ≤ k₁ then ((weylCoxeterSystem P b).simple i * p.1, p.2) else p) := by
  set g : ℕ → P.weylGroup × ℚ → P.weylGroup × ℚ := fun k p ↦
    if j₀ + 1 ≤ k ∧ k ≤ k₁ then ((weylCoxeterSystem P b).simple i * p.1, p.2) else p
  have hsnd : (l.mapIdx g).map Prod.snd = l.map Prod.snd := by
    refine List.ext_getElem (by simp) fun k _ _ ↦ ?_
    simp only [g, List.getElem_map, List.getElem_mapIdx]; split_ifs <;> rfl
  rw [linked_iff_getElem] at hl ⊢
  intro k hk_raw
  have hk : k + 1 < l.length := by simpa using hk_raw
  rw [List.map_take, hsnd, ← List.map_take]
  obtain ⟨C, hhead, hlast, hC⟩ := hl k hk
  simp only [List.getElem_mapIdx, g]
  by_cases hk₁_in : j₀ + 1 ≤ k ∧ k ≤ k₁ <;> by_cases hk₂_in : j₀ + 1 ≤ k + 1 ∧ k + 1 ≤ k₁ <;>
    simp only [hk₁_in, hk₂_in, and_self, ↓reduceIte]
  · have hnonint : ¬∃ z : ℤ,
        (t + ((l.take (k + 1)).map Prod.snd).sum) * P.coroot' i (l[k].1 • lam) = z := by
      rintro ⟨z₁, hz₁⟩
      obtain ⟨z₂, hz₂⟩ := hC.exists_mul_sub_eq_intCast hlam (P.coroot' i)
      rw [hhead, hlast] at hz₂
      refine hint (k + 1) hk (by omega) hk₂_in.2 ⟨z₁ - z₂, ?_⟩
      push_cast at hz₁ hz₂ ⊢; linear_combination hz₁ - hz₂
    have hall := hC.coroot'_smul_neg hlam i
      (by rw [hhead]; exact hneg k (by omega) (by omega) hk₁_in.2)
      (by rw [hhead]; exact hnonint)
    exact ⟨_root_.CoxeterSystem.MinimalCosetRepChain.simpleMul hlam C i (Or.inr hall),
      by simp [hhead], by simp [hlast],
      _root_.CoxeterSystem.MinimalCosetRepChain.isAChain_simpleMul_iff.mpr hC⟩
  · obtain rfl : k = k₁ := by omega
    obtain ⟨D, hDhead, hDlast, hD⟩ := hC.exists_isAChain_simple_mul_head hlam i
      (by rw [hhead]; exact hneg k (by omega) (by omega) le_rfl)
      (by rw [hlast]; exact hright (k + 1) hk rfl)
    exact ⟨D, by rw [hDhead, hhead], by rw [hDlast, hlast], hD⟩
  · obtain rfl : k = j₀ := by omega
    set s := (weylCoxeterSystem P b).simple i
    have hneg_j₀ : P.coroot' i (l[k + 1].1 • lam) < 0 := hneg (k + 1) hk (by omega) hk₂_in.2
    have hu_min : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam)
        (s * l[k + 1].1) :=
      isMinimalCosetRep_simple_mul_of_coroot'_ne_zero (hmin _ (List.getElem_mem hk)) hneg_j₀.ne
    have hu_pos : 0 < P.coroot' i ((s * l[k + 1].1) • lam) := by
      rw [coroot'_simple_mul_smul_eq_neg]; linarith
    obtain ⟨z, hz⟩ := hcutint
    have hu_int : ∃ z' : ℤ,
        (t + ((l.take (k + 1)).map Prod.snd).sum) * P.coroot' i ((s * l[k + 1].1) • lam) = z' :=
      ⟨-z, by rw [coroot'_simple_mul_smul_eq_neg, hcut]; push_cast at hz ⊢; linarith⟩
    obtain ⟨D, hDhead, hDlast, hD⟩ :=
      exists_isAChain_simple_mul_of_coroot'_pos hlam hu_min hu_pos hu_int
    exact ⟨D, by rw [hDhead, ← mul_assoc, (weylCoxeterSystem P b).simple_mul_simple_self,
      one_mul, hcut], hDlast, hD⟩
  · exact ⟨C, hhead, hlast, hC⟩

variable (b) in
private noncomputable def raiseList (i : b.support) (l : List (P.weylGroup × ℚ)) (j₀ k₁ : ℕ)
    (τ : P.weylGroup) (d θ : ℚ) : List (P.weylGroup × ℚ) :=
  l.take j₀ ++ (τ, θ * d) ::
    ([(τ, (1 - θ) * d)] ++ (l.take k₁).drop (j₀ + 1)).map
      (fun p ↦ ((weylCoxeterSystem P b).simple i * p.1, p.2)) ++
    l.drop k₁

private theorem nonneg_of_mem_raiseList (i : b.support) {l : List (P.weylGroup × ℚ)}
    (hl : ∀ p ∈ l, 0 ≤ p.2) {j₀ k₁ : ℕ} {τ : P.weylGroup} {d θ : ℚ} (hd : 0 ≤ d) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) {p : P.weylGroup × ℚ} (hp : p ∈ raiseList b i l j₀ k₁ τ d θ) : 0 ≤ p.2 := by
  simp only [raiseList, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at hp
  rcases hp with (hp | rfl | ⟨q, rfl | hq, rfl⟩) | hp
  · exact hl p (List.mem_of_mem_take hp)
  · exact mul_nonneg hθ₀ hd
  · exact mul_nonneg (by linarith) hd
  · exact hl q (List.mem_of_mem_take (List.mem_of_mem_drop hq))
  · exact hl p (List.mem_of_mem_drop hp)

private theorem sum_map_snd_raiseList (i : b.support) {l : List (P.weylGroup × ℚ)} {j₀ k₁ : ℕ}
    (hj₀k₁ : j₀ < k₁) (hk₁ : k₁ ≤ l.length) (θ : ℚ) :
    ((raiseList b i l j₀ k₁ (l[j₀]'(by omega)).1 (l[j₀]'(by omega)).2 θ).map Prod.snd).sum =
      (l.map Prod.snd).sum := by
  conv_rhs =>
    rw [← List.take_append_drop k₁ l, ← List.take_append_drop j₀ (l.take k₁),
      List.take_take, min_eq_left hj₀k₁.le,
      List.drop_eq_getElem_cons (by simp [List.length_take, min_eq_left hk₁, hj₀k₁])]
  simp only [raiseList, List.getElem_take, List.map_append, List.map_cons, List.map_map,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Function.comp_def]
  ring

private theorem linked_raiseList (hlam : lam ∈ P.dominantChamber b)
    {l : List (P.weylGroup × ℚ)} (hl : Linked P b lam 0 l)
    (hlmin : ∀ p ∈ l, (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) p.1)
    (i : b.support) {j₀ k₁ : ℕ} (hj₀k₁ : j₀ < k₁) (hk₁ : k₁ ≤ l.length) (θ : ℚ)
    (hneg : ∀ k (hk : k < l.length), j₀ ≤ k → k < k₁ → P.coroot' i (l[k].1 • lam) < 0)
    (hint : ∀ k (hk : k < l.length), j₀ < k → k < k₁ →
      ¬∃ m : ℤ, ((l.take k).map Prod.snd).sum * P.coroot' i (l[k].1 • lam) = m)
    (hright : ∀ k (hk : k < l.length), k = k₁ → 0 ≤ P.coroot' i (l[k].1 • lam))
    (hcut : ∃ m : ℤ,
      (((l.take j₀).map Prod.snd).sum + θ * (l[j₀]'(by omega)).2) *
        P.coroot' i ((l[j₀]'(by omega)).1 • lam) = m) :
    Linked P b lam 0 (raiseList b i l j₀ k₁ (l[j₀]'(by omega)).1 (l[j₀]'(by omega)).2 θ) ∧
      ∀ p ∈ raiseList b i l j₀ k₁ (l[j₀]'(by omega)).1 (l[j₀]'(by omega)).2 θ,
        (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) p.1 := by
  have hj₀ : j₀ < l.length := hj₀k₁.trans_le hk₁
  set τ := l[j₀].1
  set d := l[j₀].2
  set s := (weylCoxeterSystem P b).simple i
  have hτmin : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) τ :=
    hlmin _ (List.getElem_mem hj₀)
  set Dp : List (P.weylGroup × ℚ) :=
    l.take j₀ ++ (τ, θ * d) :: (τ, (1 - θ) * d) :: l.drop (j₀ + 1) with hDp
  have hDp_linked : Linked P b lam 0 Dp := by
    have hsplit : l = l.take j₀ ++ (τ, θ * d + (1 - θ) * d) :: l.drop (j₀ + 1) := by
      rw [show θ * d + (1 - θ) * d = d by ring, ← List.drop_eq_getElem_cons hj₀,
        List.take_append_drop]
    exact Linked.split hτmin (hsplit ▸ hl)
  have hDpmin : ∀ p ∈ Dp, (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) p.1 := by
    intro p hp; simp only [Dp, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | rfl | hp
    · exact hlmin p (List.mem_of_mem_take hp)
    · exact hτmin
    · exact hτmin
    · exact hlmin p (List.mem_of_mem_drop hp)
  have hlen_take : (l.take j₀).length = j₀ := by simp; omega
  have hDp_len : Dp.length = l.length + 1 := by simp [Dp]; omega
  have hDp_j₀ : Dp[j₀]'(by omega) = (τ, θ * d) := by
    simp only [Dp]; rw [List.getElem_append_right (by omega)]; simp [hlen_take]
  have hDp_j₀1 : Dp[j₀ + 1]'(by omega) = (τ, (1 - θ) * d) := by
    simp only [Dp]; rw [List.getElem_append_right (by omega)]; simp [hlen_take]
  have hDp_gt : ∀ k (hk : k < Dp.length), j₀ + 2 ≤ k → Dp[k] = l[k - 1]'(by omega) := by
    intro k hk hkj; simp only [Dp]; rw [List.getElem_append_right (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, k - j₀ = m + 2 := ⟨k - j₀ - 2, by omega⟩
    simp only [hlen_take, hm, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
  have hDp_fst_shift : ∀ k (hk : k < Dp.length), j₀ + 1 ≤ k →
      Dp[k].1 = (l[k - 1]'(by omega)).1 := fun k hk hkj ↦ by
    rcases hkj.eq_or_lt with heq | hkj'
    · subst heq; rw [hDp_j₀1]; simp [τ]
    · exact congrArg Prod.fst (hDp_gt k hk (by omega))
  have hcum_j₀1 : ((Dp.take (j₀ + 1)).map Prod.snd).sum =
      ((l.take j₀).map Prod.snd).sum + θ * d := by
    simp only [Dp]; rw [List.take_append, List.take_of_length_le (by omega), hlen_take,
      show j₀ + 1 - j₀ = 1 by omega]; simp
  have hcum_ge : ∀ k, j₀ + 2 ≤ k → k ≤ Dp.length →
      ((Dp.take k).map Prod.snd).sum = ((l.take (k - 1)).map Prod.snd).sum := by
    intro k hkj hk
    obtain ⟨m, rfl⟩ : ∃ m, k = j₀ + 2 + m := ⟨k - (j₀ + 2), by omega⟩
    have h1 : Dp.take (j₀ + 2 + m) =
        l.take j₀ ++ (τ, θ * d) :: (τ, (1 - θ) * d) :: (l.drop (j₀ + 1)).take m := by
      simp only [Dp]; rw [List.take_append, List.take_of_length_le (by omega), hlen_take,
        show j₀ + 2 + m - j₀ = m + 2 by omega]; rfl
    have h2 : l.take (j₀ + 2 + m - 1) = l.take j₀ ++ l[j₀] :: (l.drop (j₀ + 1)).take m := by
      rw [show j₀ + 2 + m - 1 = j₀ + 1 + m by omega, List.take_add,
        List.take_succ_eq_append_getElem hj₀, List.append_assoc, List.singleton_append]
    rw [h1, h2]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, τ, d]
    ring
  have hW := Linked.mapIdx_simple_mul_of_neg hlam hDp_linked hDpmin i (j₀ := j₀) (k₁ := k₁)
    (by omega)
    (fun k hk _ _ ↦ hDp_fst_shift k hk (by omega) ▸ hneg (k - 1) (by omega) (by omega) (by omega))
    (fun k hk _ _ ↦ by
      rw [zero_add, hcum_ge k (by omega) hk.le, hDp_fst_shift k hk (by omega)]
      exact hint (k - 1) (by omega) (by omega) (by omega))
    (fun k hk hkk ↦ by
      subst hkk; rw [hDp_gt (k₁ + 1) hk (by omega)]; exact hright k₁ (by omega) rfl)
    (by rw [hDp_j₀1, hDp_j₀])
    (by rw [zero_add, hcum_j₀1, hDp_j₀]; exact hcut)
  have hraise_eq : raiseList b i l j₀ k₁ τ d θ =
      Dp.mapIdx fun k p ↦ if j₀ + 1 ≤ k ∧ k ≤ k₁ then (s * p.1, p.2) else p := by
    have hDp' : Dp = l.take j₀ ++ (τ, θ * d) ::
        ([(τ, (1 - θ) * d)] ++ (l.take k₁).drop (j₀ + 1)) ++ l.drop k₁ := by
      rw [hDp]
      have h1 : (l.take k₁).drop (j₀ + 1) = (l.drop (j₀ + 1)).take (k₁ - (j₀ + 1)) :=
        List.drop_take
      have h2 : l.drop k₁ = (l.drop (j₀ + 1)).drop (k₁ - (j₀ + 1)) := by
        rw [List.drop_drop, show j₀ + 1 + (k₁ - (j₀ + 1)) = k₁ by omega]
      rw [show l.drop (j₀ + 1) = (l.take k₁).drop (j₀ + 1) ++ l.drop k₁ by
        rw [h1, h2, List.take_append_drop]]
      simp [List.append_assoc]
    have hB : ([(τ, (1 - θ) * d)] ++ (l.take k₁).drop (j₀ + 1)).length = k₁ - j₀ := by
      simp [List.length_take, min_eq_left hk₁]; omega
    rw [hDp']
    refine List.ext_getElem (by simp [raiseList]) fun k _ _ ↦ ?_
    simp only [raiseList, List.getElem_mapIdx, List.getElem_append, List.getElem_cons,
      List.getElem_map, List.length_append, List.length_cons, List.length_map, hlen_take, hB]
    split_ifs <;> first | rfl | omega
  rw [hraise_eq]
  refine ⟨hW, fun p hp ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  have hk' : k < Dp.length := by simpa using hk
  rw [List.getElem_mapIdx]
  split_ifs with hw
  · refine isMinimalCosetRep_simple_mul_of_coroot'_ne_zero (hDpmin _ (List.getElem_mem hk')) ?_
    rw [hDp_fst_shift k hk' hw.1]; exact (hneg (k - 1) (by omega) (by omega) (by omega)).ne
  · exact hDpmin _ (List.getElem_mem hk')

section RaiseStability

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V]

private theorem exists_raise_toPLPath_eq_ofSegments_raiseList
    (π : LSPath P b lam) (hlam : lam ∈ P.dominantChamber b) (f : M →+ V) (i : b.support)
    (F : Module.Dual 𝕜 V) (hF : ∀ m, F (f m) = (P.coroot' i m : 𝕜))
    (h1 : (π.toPLPath 𝕜 f).minHeight F ≤ -1) :
    ∃ (j₀ k₁ : ℕ) (hj₀k₁ : j₀ < k₁) (hk₁ : k₁ ≤ π.dirDurations.length) (θ : ℚ),
      0 ≤ θ ∧ θ ≤ 1 ∧
      (∀ k (hk : k < π.dirDurations.length), j₀ ≤ k → k < k₁ →
        P.coroot' i (π.dirDurations[k].1 • lam) < 0) ∧
      (∀ k (hk : k < π.dirDurations.length), j₀ < k → k < k₁ →
        ¬∃ m : ℤ, ((π.dirDurations.take k).map Prod.snd).sum *
          P.coroot' i (π.dirDurations[k].1 • lam) = m) ∧
      (∀ k (hk : k < π.dirDurations.length), k = k₁ →
        0 ≤ P.coroot' i (π.dirDurations[k].1 • lam)) ∧
      (∃ m : ℤ,
        (((π.dirDurations.take j₀).map Prod.snd).sum +
          θ * (π.dirDurations[j₀]'(hj₀k₁.trans_le hk₁)).2) *
          P.coroot' i ((π.dirDurations[j₀]'(hj₀k₁.trans_le hk₁)).1 • lam) = m) ∧
      PLPath.raise F (f (P.root i)) (π.toPLPath 𝕜 f) = some (PLPath.ofSegments 𝕜
        ((raiseList b i π.dirDurations j₀ k₁
            (π.dirDurations[j₀]'(hj₀k₁.trans_le hk₁)).1
            (π.dirDurations[j₀]'(hj₀k₁.trans_le hk₁)).2 θ).map
          fun p ↦ (p.2 : 𝕜) • f (p.1 • lam))) := by
  obtain ⟨j₀', k₁, θ', hj₀k₁, hk₁len, hθ0', hθ1', hmin, -, hfall, hcross, -, hraise⟩ :=
    exists_raise_toPLPath_eq π hlam f i F hF (f (P.root i)) h1
  obtain ⟨z, hz⟩ := π.exists_minHeight_eq_intCast hlam f i F hF
  have hminH : (π.toPLPath 𝕜 f).minHeight F =
      PLPath.listMinHeight F (π.dirDurations.map fun p ↦ (p.2 : 𝕜) • f (p.1 • lam)) := by
    rw [toPLPath_def, PLPath.minHeight_ofSegments, map_snd_timed]
  rw [map_snd_timed] at hmin hfall hcross hraise
  set D := π.dirDurations
  set seg : P.weylGroup × ℚ → V := fun p ↦ (p.2 : 𝕜) • f (p.1 • lam) with hseg
  set H : P.weylGroup → ℚ := fun w ↦ (P.coroot' i (w • lam) : ℚ)
  set hgt : ℕ → ℚ := fun k ↦ ((D.take k).map fun p ↦ p.2 * H p.1).sum
  set cum : ℕ → ℚ := fun k ↦ ((D.take k).map Prod.snd).sum
  have hHdef : ∀ w, H w = (P.coroot' i (w • lam) : ℚ) := fun _ ↦ rfl
  set j₀ : ℕ := (j₀' : ℕ)
  have hk₁ : k₁ ≤ D.length := by rwa [length_dirDurations]
  have hj₀lt : j₀ < D.length := hj₀k₁.trans_le hk₁
  set τ := (π.dir j₀').1
  set d := π.duration j₀'
  have hDj₀ : D[j₀] = (τ, d) := by rw [getElem_dirDurations]
  have hdpos : ∀ k (hk : k < D.length), 0 < D[k].2 := fun k hk ↦ by
    rw [getElem_dirDurations]; exact π.duration_pos _
  have hHF : ∀ k, F ((D.map seg).take k).sum = (hgt k : 𝕜) := fun k ↦ by
    simp only [hgt, ← List.map_take, map_list_sum, List.map_map, Rat.cast_list_sum]
    congr 1; exact List.map_congr_left fun p _ ↦ by simp [seg, H, hF]
  have hgt_succ : ∀ k (hk : k < D.length), hgt (k + 1) = hgt k + D[k].2 * H D[k].1 := fun k hk ↦ by
    simp only [hgt, List.map_take]
    rw [List.sum_take_succ _ _ (by simpa using hk), List.getElem_map]
  have hFseg : F ((d : 𝕜) • f (τ • lam)) = ((d * H τ : ℚ) : 𝕜) := by simp [H, hF]
  have hgtk₁ : hgt k₁ = z := by rw [hHF, hz] at hmin; exact_mod_cast hmin
  have hfall' : ∀ k, j₀ ≤ k → k < k₁ → hgt (k + 1) < hgt k := fun k hj₀k hkk₁ ↦ by
    have := hfall k hj₀k hkk₁; rwa [hHF, hHF, Rat.cast_lt] at this
  have hnegH : ∀ k (hk : k < D.length), j₀ ≤ k → k < k₁ → H D[k].1 < 0 := fun k hk hj₀k hkk₁ ↦ by
    have := hfall' k hj₀k hkk₁; rw [hgt_succ k hk] at this
    exact neg_of_mul_neg_right (by linarith) (hdpos k hk).le
  have hdH : d * H τ < 0 := by
    have := hnegH j₀ hj₀lt le_rfl hj₀k₁; rw [hDj₀] at this
    exact mul_neg_of_pos_of_neg (π.duration_pos _) this
  set θ : ℚ := (z + 1 - hgt j₀) / (d * H τ) with hθ
  have hθd : θ * (d * H τ) = z + 1 - hgt j₀ := div_mul_cancel₀ _ hdH.ne
  have hθ' : θ' = θ := by
    have hc := hcross; rw [hHF, hz, hFseg] at hc
    have hc' : θ' * ((d * H τ : ℚ) : 𝕜) = ((z + 1 - hgt j₀ : ℚ) : 𝕜) := by
      push_cast at hc ⊢; linear_combination hc
    rw [hθ, Rat.cast_div, eq_div_iff (by exact_mod_cast hdH.ne), hc']
  rw [hθ'] at hθ0' hθ1' hraise
  have hθ0 : 0 ≤ θ := by exact_mod_cast hθ0'
  have hθ1 : θ < 1 := by exact_mod_cast hθ1'
  have hanti : ∀ m k, j₀ ≤ k → k + m ≤ k₁ → hgt (k + m) ≤ hgt k := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      exact fun k hk _ ↦ (hfall' (k + m) (by omega) (by omega)).le.trans (ih k hk (by omega))
  have hbetween : ∀ k, j₀ < k → k < k₁ → (z : ℚ) < hgt k ∧ hgt k < z + 1 := fun k hj₀k hkk₁ ↦ by
    refine ⟨?_, ?_⟩
    · have h₂ := hanti (k₁ - (k + 1)) (k + 1) (by omega) (by omega)
      rw [show k + 1 + (k₁ - (k + 1)) = k₁ by omega, hgtk₁] at h₂
      linarith [hfall' k (by omega) hkk₁]
    · have h₁ : hgt (j₀ + 1) = hgt j₀ + d * H τ := by rw [hgt_succ j₀ hj₀lt, hDj₀]
      have h₂ := hanti (k - (j₀ + 1)) (j₀ + 1) (by omega) (by omega)
      rw [show j₀ + 1 + (k - (j₀ + 1)) = k by omega] at h₂
      have h1sub : 0 < (1 - θ) * (-(d * H τ)) := mul_pos (by linarith) (by linarith)
      nlinarith
  have hrightH : ∀ k (hk : k < D.length), k = k₁ → 0 ≤ H D[k].1 := fun k hk hkk ↦ by
    subst hkk
    have hle := PLPath.listMinHeight_le_apply_sum_take (f := F) (D.map seg) (k + 1)
    rw [← hminH, hz, hHF] at hle
    have hle' : (z : ℚ) ≤ hgt (k + 1) := by exact_mod_cast hle
    have hstep := hgt_succ k hk; rw [hgtk₁] at hstep
    exact nonneg_of_mul_nonneg_right (by linarith) (hdpos k hk)
  have hcong : ∀ k (hk : k < D.length), ∃ m : ℤ, hgt k - cum k * H D[k].1 = m := fun k hk ↦
    π.linked_dirDurations.exists_sum_take_sub_mul_eq_intCast hlam (P.coroot' i) hk
  refine ⟨j₀, k₁, hj₀k₁, hk₁, θ, hθ0, hθ1.le,
    fun k hk hj₀k hkk₁ ↦ by exact_mod_cast (hHdef _ ▸ hnegH k hk hj₀k hkk₁),
    fun k hk hj₀k hkk₁ ⟨m, hm⟩ ↦ ?_,
    fun k hk hkk ↦ by exact_mod_cast (hHdef _ ▸ hrightH k hk hkk), ?_, ?_⟩
  · obtain ⟨m', hm'⟩ := hcong k hk
    obtain ⟨h₁, h₂⟩ := hbetween k hj₀k hkk₁
    have hk' : hgt k = ((m' + m : ℤ) : ℚ) := by simp only [H] at hm'; push_cast; linarith
    rw [hk'] at h₁ h₂
    have : z < m' + m := by exact_mod_cast h₁
    have : m' + m < z + 1 := by exact_mod_cast h₂
    omega
  · obtain ⟨m, hm⟩ := hcong j₀ hj₀lt
    refine ⟨z + 1 - m, ?_⟩
    rw [hDj₀] at hm ⊢; simp only [H] at hm hθd; push_cast; linear_combination hθd - hm
  · rw [hraise, hDj₀]; congr 2
    have hσ : ∀ (w : P.weylGroup) (c : 𝕜),
        c • f (((weylCoxeterSystem P b).simple i * w) • lam) =
          Module.preReflection (f (P.root i)) F (c • f (w • lam)) := fun w c ↦ by
      rw [(Module.preReflection (f (P.root i)) F).map_smul,
        ← P.map_reflection_eq_preReflection i hF, simple_mul_smul_eq_reflection]
    simp only [raiseList, hseg, List.map_append, List.map_cons, List.map_nil, List.map_map,
      List.map_take, List.map_drop, Function.comp_def, hσ, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_one]

/-- **Littelmann's raising operator preserves Lakshmibai–Seshadri paths.** Let `π` be an LS path of
dominant shape `λ`, realized in `V` by `f`, let `αᵢ` be a simple root, and let `F` be a form on `V`
inducing the simple coroot pairing `⟨-, αᵢ^∨⟩`. If the raising operator `e_{αᵢ}` is defined on the
path of `π`, then its result is again the path of an LS path of shape `λ`. -/
theorem exists_toPLPath_eq_of_raise_eq_some (π : LSPath P b lam)
    (hlam : lam ∈ P.dominantChamber b) (f : M →+ V) (i : b.support) (F : Module.Dual 𝕜 V)
    (hF : ∀ m, F (f m) = (P.coroot' i m : 𝕜)) {q : PLPath 𝕜 V}
    (hq : PLPath.raise F (f (P.root i)) (π.toPLPath 𝕜 f) = some q) :
    ∃ π' : LSPath P b lam, π'.toPLPath 𝕜 f = q := by
  have := P.flip_isReduced
  have h1 : (π.toPLPath 𝕜 f).minHeight F ≤ -1 := by
    by_contra h
    exact Option.some_ne_none _ (hq.symm.trans ((PLPath.raise_eq_none_iff).mpr (not_le.mp h)))
  obtain ⟨j₀, k₁, hj₀k₁, hk₁, θ, hθ₀, hθ₁, hneg, hint, hright, hcut, hraise⟩ :=
    exists_raise_toPLPath_eq_ofSegments_raiseList π hlam f i F hF h1
  obtain ⟨hL, hLmin⟩ := linked_raiseList hlam π.linked_dirDurations
    (fun _ hp ↦ π.isMinimalCosetRep_of_mem_dirDurations hp) i hj₀k₁ hk₁ θ hneg hint hright hcut
  refine ⟨ofLinked _ hLmin
    (fun _ hp ↦ nonneg_of_mem_raiseList i (fun _ hp ↦ (π.pos_of_mem_dirDurations hp).le)
      (π.pos_of_mem_dirDurations (List.getElem_mem (hj₀k₁.trans_le hk₁))).le hθ₀ hθ₁ hp)
    (by rw [sum_map_snd_raiseList i hj₀k₁ hk₁, sum_map_snd_dirDurations]) hL, ?_⟩
  rw [toPLPath_ofLinked]
  exact Option.some.inj (hraise.symm.trans hq)

/-- **Words of lowering operators preserve Lakshmibai–Seshadri paths.** -/
theorem exists_toPLPath_eq_of_lowerWord_eq_some (π : LSPath P b lam)
    (hlam : lam ∈ P.dominantChamber b) (f : M →+ V) (F : b.support → Module.Dual 𝕜 V)
    (hF : ∀ i m, F i (f m) = (P.coroot' i m : 𝕜)) (w : List b.support) {q : PLPath 𝕜 V}
    (hq : PLPath.lowerWord F (fun i ↦ f (P.root i)) w (π.toPLPath 𝕜 f) = some q) :
    ∃ π' : LSPath P b lam, π'.toPLPath 𝕜 f = q := by
  have := P.flip_isReduced
  induction w generalizing π with
  | nil => rw [PLPath.lowerWord_nil, Option.some.injEq] at hq; exact ⟨π, hq⟩
  | cons i w ih =>
    rw [PLPath.lowerWord_cons, Option.bind_eq_some_iff] at hq
    obtain ⟨r, hr, hq⟩ := hq
    obtain ⟨π₁, rfl⟩ := exists_toPLPath_eq_of_lower_eq_some π hlam f i (F i) (hF i) hr
    exact ih π₁ hq

/-- **Words of raising operators preserve Lakshmibai–Seshadri paths.** -/
theorem exists_toPLPath_eq_of_raiseWord_eq_some (π : LSPath P b lam)
    (hlam : lam ∈ P.dominantChamber b) (f : M →+ V) (F : b.support → Module.Dual 𝕜 V)
    (hF : ∀ i m, F i (f m) = (P.coroot' i m : 𝕜)) (w : List b.support) {q : PLPath 𝕜 V}
    (hq : PLPath.raiseWord F (fun i ↦ f (P.root i)) w (π.toPLPath 𝕜 f) = some q) :
    ∃ π' : LSPath P b lam, π'.toPLPath 𝕜 f = q := by
  induction w generalizing π with
  | nil => rw [PLPath.raiseWord_nil, Option.some.injEq] at hq; exact ⟨π, hq⟩
  | cons i w ih =>
    rw [PLPath.raiseWord_cons, Option.bind_eq_some_iff] at hq
    obtain ⟨r, hr, hq⟩ := hq
    obtain ⟨π₁, rfl⟩ := exists_toPLPath_eq_of_raise_eq_some π hlam f i (F i) (hF i) hr
    exact ih π₁ hq

end RaiseStability

end FallingWindow

end PaperLib.LSPath
