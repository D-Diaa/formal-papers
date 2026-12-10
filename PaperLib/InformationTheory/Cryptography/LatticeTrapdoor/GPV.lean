/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.GPV.SampleD
public import PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.GPV.SamplePre
public import PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.GPV.Signature
public import PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.GPV.IBESim
public import PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.GPV.IBESlot
public import PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.GPV.IBEEager
public import PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.GPV.IBE

/-!
# GPV '08 Lattice Trapdoors, Klein–GPV `SampleD`, Hash-and-Sign Signatures & Dual-Regev IBE

Hub module re-exporting the complete formalization of the Gentry–Peikert–Vaikuntanathan lattice
trapdoor framework ([GentryPeikertVaikuntanathan2008]; [Klein2000]) on top of `CslibFrontier`:

1. **`GPV.SampleD`** (GPV '08 Theorem 4.1 / Klein '00): descending randomized nearest-plane
   discrete Gaussian sampler `gpvSampleD`, exact mass product formula `gpvSampleD_apply_toReal`,
   zero-covolume smoothing-parameter statistical-distance bound
   `gpvSampleD_closeTo_discreteGaussian`, and exact 1D witness `witness_gpv_sampleD_1d`.
2. **`GPV.SamplePre`** (GPV '08 Section 5 / MP '12): full-rank `Λ_q^⊥(A)` trapdoor basis
   `gpvMPFullBasis`, preimage sampler `gpvSamplePre` with exact syndrome, coset-Gaussian closeness,
   Gaussian tail bound, unbounded support counterexample `gpvSamplePre_not_bounded`, rejection-
   truncated `gpvSamplePreBounded`, and quantized `gpvMPTrapdoor : DualRegev.GPVTrapdoor`
   satisfying `SamplesShortPreimages bound`.
3. **`GPV.Signature`** (GPV '08 Theorem 6.1): salted hash-and-sign `ROMSignature.Scheme`
   (`gpvSigScheme`), zero-error correctness `gpvSig_correct`, and tight concrete EUF-CMA → SIS
   reductions `gpv_euf_cma_to_sis` and `gpv_euf_cma_to_sisAdvantage`.
4. **`GPV.IBESim`, `GPV.IBESlot`, `GPV.IBEEager`, `GPV.IBE`** (GPV '08 Section 7.2): Dual-Regev IBE
   instantiation `gpvIBE : Cslib.Crypto.IBE`, zero-error correctness `gpvIBE_correct`, adaptive ROM
   IND-ID-CPA reduction `gpvIBE_ind_id_cpa_advantage_le` directly to `DualRegev.advantage_game_le`
   (`DecisionLWE` with `m + 1` samples), and concrete non-vacuity witnesses
   `witness_gpvIBE_params`, `witness_gpvIBE_small_margin`, and `witness_gpvIBE_pigeonhole_bound`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New Cryptographic
  Constructions*, STOC 2008, pp. 197–206][GentryPeikertVaikuntanathan2008].
* [P. Klein, *Finding the Closest Lattice Vector When It's Unusually Close*, SODA 2000,
  pp. 937–941][Klein2000].
* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller*,
  EUROCRYPT 2012, pp. 700–718][MicciancioPeikert2012].
-/
