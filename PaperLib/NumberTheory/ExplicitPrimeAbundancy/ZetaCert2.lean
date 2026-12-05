module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 2

Pure-`Nat` kernel-verified sign-change certificate block 2 for `hardyZ` on
`[2250711/1024, 3039048/1024]`, yielding 737 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree2a : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 2250711 16 25 false) (lf 1 2251756 16 27 true))
          (nd2 (lf 1 2252636 16 27 false) (lf 1 2253476 16 27 true))
          (nd2 (lf 1 2254991 16 23 false) (lf 1 2256445 16 27 true))
          (nd2 (lf 1 2257347 16 25 false) (lf 1 2258371 16 25 true)))
        (nd4
          (nd2 (lf 1 2259456 16 25 false) (lf 1 2260480 16 27 true))
          (nd2 (lf 1 2261524 16 25 false) (lf 1 2262692 16 25 true))
          (nd2 (lf 1 2263593 16 27 false) (lf 1 2264760 16 23 true))
          (nd2 (lf 1 2266092 16 23 false) (lf 1 2267382 16 25 true)))
        (nd4
          (nd2 (lf 1 2268488 16 27 false) (lf 1 2269245 16 31 true))
          (nd2 (lf 1 2270167 16 25 false) (lf 1 2271273 16 25 true))
          (nd2 (lf 1 2272440 16 23 false) (lf 1 2273628 16 25 true))
          (nd2 (lf 1 2274918 16 23 false) (lf 1 2276168 16 31 true)))
        (nd4
          (nd2 (lf 1 2276823 16 27 false) (lf 1 2278072 16 23 true))
          (nd2 (lf 1 2279342 16 27 false) (lf 1 2280223 16 27 true))
          (nd2 (lf 1 2281103 16 27 false) (lf 1 2282127 16 25 true))
          (nd2 (lf 1 2283540 16 23 false) (lf 1 2284913 16 25 true))))
      (nd4
        (nd4
          (nd2 (lf 1 2285978 16 25 false) (lf 1 2286920 16 27 true))
          (nd2 (lf 1 2287903 16 25 false) (lf 1 2288845 16 27 true))
          (nd2 (lf 1 2289910 16 25 false) (lf 1 2291159 16 23 true))
          (nd2 (lf 1 2292367 16 25 false) (lf 1 2293371 16 25 true)))
        (nd4
          (nd2 (lf 1 2294559 16 23 false) (lf 1 2295828 16 25 true))
          (nd2 (lf 1 2296812 16 27 false) (lf 1 2297754 16 27 true))
          (nd2 (lf 1 2298819 16 25 false) (lf 1 2299699 16 29 true))
          (nd2 (lf 1 2300764 16 25 false) (lf 1 2302239 16 23 true)))
        (nd4
          (nd2 (lf 2 2303652 16 30 false) (lf 1 2304451 16 25 true))
          (nd2 (lf 1 2305475 16 27 false) (lf 1 2306355 16 27 true))
          (nd2 (lf 1 2307604 16 23 false) (lf 2 2308772 16 39 true))
          (nd2 (lf 1 2309550 16 25 false) (lf 1 2310799 16 23 true)))
        (nd4
          (nd2 (lf 1 2312090 16 25 false) (lf 1 2313216 16 25 true))
          (nd2 (lf 1 2314383 16 25 false) (lf 1 2315510 16 27 true))
          (nd2 (lf 1 2316390 16 27 false) (lf 2 2317062 16 39 true))
          (nd2 (lf 1 2318316 16 23 false) (lf 1 2319585 16 25 true))))
      (nd4
        (nd4
          (nd2 (lf 1 2320876 16 23 false) (lf 1 2322043 16 29 true))
          (nd2 (lf 1 2323005 16 25 false) (lf 1 2324050 16 27 true))
          (nd2 (lf 1 2325115 16 25 false) (lf 1 2326200 16 27 true))
          (nd2 (lf 1 2327245 16 25 false) (lf 1 2328228 16 27 true)))
        (nd4
          (nd2 (lf 1 2329190 16 25 false) (lf 1 2330644 16 23 true))
          (nd2 (lf 1 2332099 16 27 false) (lf 1 2332938 16 29 true))
          (nd2 (lf 1 2333778 16 27 false) (lf 1 2334884 16 26 true))
          (nd2 (lf 1 2335867 16 28 false) (lf 1 2336891 16 24 true)))
        (nd4
          (nd2 (lf 1 2338181 16 24 false) (lf 1 2339430 16 24 true))
          (nd2 (lf 1 2340516 16 26 false) (lf 1 2341499 16 26 true))
          (nd2 (lf 1 2342687 16 24 false) (lf 1 2343854 16 28 true))
          (nd2 (lf 1 2344755 16 28 false) (lf 1 2345656 16 26 true)))
        (nd4
          (nd2 (lf 1 2346578 16 26 false) (lf 1 2347971 16 22 true))
          (nd2 (lf 1 2349322 16 26 false) (lf 1 2350428 16 24 true))
          (nd2 (lf 1 2351596 16 28 false) (lf 2 2352333 16 30 true))
          (nd2 (lf 1 2353275 16 26 false) (lf 1 2354483 16 24 true))))
      (nd4
        (nd4
          (nd2 (lf 1 2355712 16 26 false) (lf 2 2356572 16 30 true))
          (nd2 (lf 1 2357760 16 24 false) (lf 1 2359071 16 24 true))
          (nd2 (lf 1 2360197 16 24 false) (lf 1 2361303 16 26 true))
          (nd2 (lf 1 2362286 16 28 false) (lf 1 2363187 16 28 true)))
        (nd4
          (nd2 (lf 1 2364211 16 26 false) (lf 1 2365112 16 28 true))
          (nd2 (lf 1 2366525 16 22 false) (lf 1 2368000 16 26 true))
          (nd2 (lf 1 2368942 16 30 false) (lf 1 2369761 16 26 true))
          (nd2 (lf 1 2370908 16 24 false) (lf 1 2372076 16 26 true)))
        (nd4
          (nd2 (lf 1 2373038 16 26 false) (lf 1 2374021 16 26 true))
          (nd2 (lf 1 2375148 16 24 false) (lf 1 2376233 16 26 true))
          (nd2 (lf 1 2377544 16 24 false) (lf 1 2378895 16 26 true))
          (nd2 (lf 1 2379776 16 26 false) (lf 1 2380780 16 28 true)))
        (nd4
          (nd2 (lf 2 2381558 16 30 false) (lf 1 2382623 16 24 true))
          (nd2 (lf 1 2383892 16 24 false) (lf 1 2385060 16 24 true))
          (nd2 (lf 1 2386248 16 24 false) (lf 1 2387395 16 26 true))
          (nd2 (lf 1 2388419 16 26 false) (lf 1 2389361 16 28 true)))))
    (nd2
      (nd4
        (nd4
          (nd2 (lf 1 2390569 16 24 false) (lf 2 2391736 16 30 true))
          (nd2 (lf 1 2392371 16 28 false) (lf 1 2393395 16 26 true))
          (nd2 (lf 1 2394829 16 24 false) (lf 1 2396262 16 24 true))
          (nd2 (lf 1 2397245 16 30 false) (lf 1 2398188 16 26 true)))
        (nd4
          (nd2 (lf 1 2399191 16 28 false) (lf 1 2400092 16 26 true))
          (nd2 (lf 1 2401239 16 26 false) (lf 1 2402345 16 26 true))
          (nd2 (lf 1 2403533 16 24 false) (lf 1 2404721 16 26 true))
          (nd2 (lf 1 2405683 16 26 false) (lf 1 2406932 16 24 true)))
        (nd4
          (nd2 (lf 1 2408202 16 28 false) (lf 1 2408940 16 30 true))
          (nd2 (lf 1 2409882 16 26 false) (lf 1 2410967 16 26 true))
          (nd2 (lf 1 2411950 16 26 false) (lf 1 2413302 16 24 true))
          (nd2 (lf 1 2414715 16 24 false) (lf 1 2415780 16 30 true)))
        (nd4
          (nd2 (lf 1 2416538 16 28 false) (lf 1 2417541 16 26 true))
          (nd2 (lf 1 2418708 16 26 false) (lf 1 2419814 16 26 true))
          (nd2 (lf 1 2420838 16 26 false) (lf 1 2421740 16 28 true))
          (nd2 (lf 1 2423071 16 24 false) (lf 1 2424402 16 26 true))))
      (nd3
        (nd4
          (nd2 (lf 1 2425405 16 26 false) (lf 1 2426511 16 28 true))
          (nd2 (lf 1 2427474 16 28 false) (lf 1 2428416 16 28 true))
          (nd2 (lf 1 2429153 16 30 false) (lf 1 2430546 16 24 true))
          (nd2 (lf 1 2431939 16 26 false) (lf 1 2432963 16 26 true)))
        (nd4
          (nd2 (lf 1 2434048 16 26 false) (lf 1 2435052 16 30 true))
          (nd2 (lf 1 2436096 16 26 false) (lf 1 2437243 16 28 true))
          (nd2 (lf 1 2438185 16 26 false) (lf 1 2439209 16 26 true))
          (nd2 (lf 1 2440172 16 26 false) (lf 1 2441441 16 24 true)))
        (nd4
          (nd2 (lf 1 2442834 16 24 false) (lf 1 2444063 16 28 true))
          (nd2 (lf 1 2444861 16 32 false) (lf 1 2445660 16 28 true))
          (nd2 (lf 1 2446746 16 26 false) (lf 1 2447954 16 26 true))
          (nd2 (lf 1 2448916 16 28 false) (lf 1 2450166 16 24 true)))))

private theorem certTree2a_ok :
    checkCertTree certTree2a = some (2250711, false, 2450166, true, 183) := by
  decide

private def certTree2b : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 2451476 16 26 false) (lf 1 2452357 16 26 true))
          (nd2 (lf 1 2453463 16 26 false) (lf 1 2454671 16 26 true))
          (nd2 (lf 1 2455716 16 28 false) (lf 1 2456576 16 28 true))
          (nd2 (lf 1 2457436 16 28 false) (lf 1 2458563 16 24 true)))
        (nd4
          (nd2 (lf 1 2459996 16 24 false) (lf 1 2461368 16 28 true))
          (nd2 (lf 1 2462167 16 26 false) (lf 1 2463273 16 26 true))
          (nd2 (lf 1 2464256 16 30 false) (lf 1 2465075 16 26 true))
          (nd2 (lf 1 2466345 16 24 false) (lf 1 2467492 16 30 true)))
        (nd4
          (nd2 (lf 1 2468434 16 26 false) (lf 1 2469581 16 26 true))
          (nd2 (lf 1 2470892 16 24 false) (lf 1 2472100 16 30 true))
          (nd2 (lf 1 2472960 16 26 false) (lf 1 2474025 16 28 true))
          (nd2 (lf 1 2474926 16 28 false) (lf 1 2475848 16 26 true)))
        (nd4
          (nd2 (lf 1 2476995 16 24 false) (lf 1 2478367 16 24 true))
          (nd2 (lf 1 2479698 16 26 false) (lf 1 2480660 16 28 true))
          (nd2 (lf 1 2481418 16 30 false) (lf 1 2482565 16 26 true))
          (nd2 (lf 1 2483814 16 26 false) (lf 1 2484777 16 28 true))))
      (nd4
        (nd4
          (nd2 (lf 1 2485576 16 28 false) (lf 1 2486784 16 24 true))
          (nd2 (lf 1 2488033 16 26 false) (lf 1 2489242 16 24 true))
          (nd2 (lf 1 2490470 16 26 false) (lf 1 2491515 16 28 true))
          (nd2 (lf 2 2492207 16 41 false) (lf 1 2493194 16 26 true)))
        (nd4
          (nd2 (lf 1 2494259 16 26 false) (lf 1 2495508 16 24 true))
          (nd2 (lf 1 2496737 16 26 false) (lf 1 2497823 16 26 true))
          (nd2 (lf 1 2498929 16 26 false) (lf 1 2499973 16 26 true))
          (nd2 (lf 1 2501059 16 26 false) (lf 1 2502042 16 28 true)))
        (nd4
          (nd2 (lf 1 2503107 16 26 false) (lf 1 2504131 16 30 true))
          (nd2 (lf 1 2504827 16 28 false) (lf 1 2506383 16 22 true))
          (nd2 (lf 2 2507878 16 31 false) (lf 1 2508677 16 26 true))
          (nd2 (lf 1 2509660 16 28 false) (lf 1 2510602 16 26 true)))
        (nd4
          (nd2 (lf 1 2511647 16 26 false) (lf 1 2512691 16 26 true))
          (nd2 (lf 1 2513818 16 26 false) (lf 1 2514944 16 26 true))
          (nd2 (lf 1 2516132 16 26 false) (lf 1 2517217 16 28 true))
          (nd2 (lf 1 2518323 16 26 false) (lf 1 2519552 16 26 true))))
      (nd4
        (nd4
          (nd2 (lf 1 2520535 16 32 false) (lf 1 2521231 16 30 true))
          (nd2 (lf 1 2522214 16 26 false) (lf 1 2523443 16 24 true))
          (nd2 (lf 1 2524713 16 24 false) (lf 1 2526003 16 24 true))
          (nd2 (lf 1 2527130 16 30 false) (lf 1 2527990 16 28 true)))
        (nd4
          (nd2 (lf 1 2528829 16 30 false) (lf 1 2530017 16 26 true))
          (nd2 (lf 1 2531226 16 28 false) (lf 1 2532086 16 28 true))
          (nd2 (lf 1 2533110 16 26 false) (lf 1 2534318 16 24 true))
          (nd2 (lf 1 2535629 16 24 false) (lf 1 2536878 16 28 true)))
        (nd4
          (nd2 (lf 1 2537677 16 34 false) (lf 1 2538701 16 26 true))
          (nd2 (lf 1 2539725 16 32 false) (lf 1 2540524 16 28 true))
          (nd2 (lf 1 2541691 16 26 false) (lf 1 2543084 16 24 true))
          (nd2 (lf 1 2544394 16 28 false) (lf 1 2545111 16 28 true)))
        (nd4
          (nd2 (lf 1 2546258 16 26 false) (lf 1 2547405 16 28 true))
          (nd2 (lf 1 2548408 16 26 false) (lf 1 2549412 16 28 true))
          (nd2 (lf 1 2550374 16 26 false) (lf 1 2551337 16 28 true))
          (nd2 (lf 1 2552586 16 24 false) (lf 1 2553958 16 24 true))))
      (nd4
        (nd4
          (nd2 (lf 1 2555167 16 28 false) (lf 1 2556068 16 30 true))
          (nd2 (lf 1 2556969 16 28 false) (lf 1 2557768 14 38 true))
          (nd2 (lf 1 2558996 16 24 false) (lf 1 2560205 16 28 true))
          (nd2 (lf 1 2561147 16 26 false) (lf 1 2562417 16 24 true)))
        (nd4
          (nd2 (lf 1 2563645 16 28 false) (lf 1 2564506 16 28 true))
          (nd2 (lf 1 2565652 16 26 false) (lf 1 2566840 16 28 true))
          (nd2 (lf 1 2567700 16 30 false) (lf 1 2568561 16 28 true))
          (nd2 (lf 1 2569503 16 26 false) (lf 1 2570936 16 24 true)))
        (nd4
          (nd2 (lf 1 2572329 16 26 false) (lf 1 2573332 16 28 true))
          (nd2 (lf 1 2574254 16 29 false) (lf 1 2575176 16 27 true))
          (nd2 (lf 1 2576282 16 27 false) (lf 1 2577265 16 29 true))
          (nd2 (lf 1 2578350 16 25 false) (lf 1 2579538 16 27 true)))
        (nd4
          (nd2 (lf 1 2580521 16 27 false) (lf 1 2581688 16 25 true))
          (nd2 (lf 1 2582999 16 25 false) (lf 1 2584146 16 29 true))
          (nd2 (lf 1 2584904 16 29 false) (lf 1 2585825 16 27 true))
          (nd2 (lf 1 2586911 16 27 false) (lf 1 2587812 16 29 true)))))
    (nd2
      (nd4
        (nd4
          (nd2 (lf 1 2589143 16 25 false) (lf 1 2590495 16 27 true))
          (nd2 (lf 1 2591560 16 27 false) (lf 1 2592522 16 31 true))
          (nd2 (lf 1 2593382 16 27 false) (lf 1 2594550 16 25 true))
          (nd2 (lf 1 2595738 16 27 false) (lf 1 2596659 16 29 true)))
        (nd4
          (nd2 (lf 1 2597417 16 29 false) (lf 1 2598728 16 25 true))
          (nd2 (lf 1 2600100 16 25 false) (lf 1 2601226 16 29 true))
          (nd2 (lf 1 2602209 16 27 false) (lf 1 2603315 16 29 true))
          (nd2 (lf 1 2604073 16 31 false) (lf 1 2604954 16 27 true)))
        (nd4
          (nd2 (lf 1 2606223 16 25 false) (lf 1 2607432 16 27 true))
          (nd2 (lf 1 2608579 16 25 false) (lf 1 2609684 16 27 true))
          (nd2 (lf 1 2610668 16 27 false) (lf 1 2611835 16 27 true))
          (nd2 (lf 1 2612879 16 31 false) (lf 1 2613842 16 27 true)))
        (nd4
          (nd2 (lf 1 2614784 16 31 false) (lf 1 2615788 16 27 true))
          (nd2 (lf 1 2616812 16 27 false) (lf 1 2618204 16 23 true))
          (nd2 (lf 1 2619699 16 29 false) (lf 1 2620416 16 33 true))
          (nd2 (lf 1 2621256 16 29 false) (lf 1 2622321 16 27 true))))
      (nd4
        (nd4
          (nd2 (lf 1 2623406 16 27 false) (lf 1 2624471 16 27 true))
          (nd2 (lf 1 2625475 16 27 false) (lf 1 2626703 16 25 true))
          (nd2 (lf 1 2627850 16 29 false) (lf 1 2628895 16 25 true))
          (nd2 (lf 1 2630103 16 27 false) (lf 1 2631127 16 27 true)))
        (nd4
          (nd2 (lf 1 2632110 16 29 false) (lf 1 2632970 16 31 true))
          (nd2 (lf 1 2633769 16 29 false) (lf 1 2635141 16 25 true))
          (nd2 (lf 1 2636513 16 25 false) (lf 1 2637578 16 27 true))
          (nd2 (lf 1 2638623 16 27 false) (lf 1 2639647 16 31 true)))
        (nd4
          (nd2 (lf 1 2640466 16 29 false) (lf 1 2641592 16 27 true))
          (nd2 (lf 1 2642780 16 27 false) (lf 1 2643722 16 29 true))
          (nd2 (lf 1 2644603 16 27 false) (lf 1 2645934 16 25 true))
          (nd2 (lf 1 2647265 16 27 false) (lf 1 2648351 16 27 true)))
        (lf 1 2649334 16 29 false)))

private theorem certTree2b_ok :
    checkCertTree certTree2b = some (2451476, false, 2649334, false, 184) := by
  decide

private def certTree2c : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 2650112 16 29 true) (lf 1 2651156 16 27 false))
          (nd2 (lf 1 2652160 16 27 true) (lf 1 2653225 16 25 false))
          (nd2 (lf 1 2654556 16 25 true) (lf 1 2655846 16 29 false))
          (nd2 (lf 1 2656727 16 29 true) (lf 1 2657608 16 29 false)))
        (nd4
          (nd2 (lf 1 2658857 16 25 true) (lf 1 2660086 16 33 false))
          (nd2 (lf 1 2660680 16 31 true) (lf 1 2661806 16 27 false))
          (nd2 (lf 1 2662810 16 29 true) (lf 1 2664059 16 25 false))
          (nd2 (lf 1 2665411 16 25 true) (lf 1 2666537 16 27 false)))
        (nd4
          (nd2 (lf 1 2667479 16 29 true) (lf 1 2668360 16 29 false))
          (nd2 (lf 1 2669220 16 29 true) (lf 1 2670346 16 27 false))
          (nd2 (lf 1 2671555 16 27 true) (lf 1 2672640 16 27 false))
          (nd2 (lf 1 2673684 16 27 true) (lf 1 2674893 16 25 false)))
        (nd4
          (nd2 (lf 1 2676040 16 29 true) (lf 1 2676982 16 27 false))
          (nd2 (lf 1 2678047 16 27 true) (lf 1 2679112 16 29 false))
          (nd2 (lf 1 2679931 16 33 true) (lf 1 2680750 16 27 false))
          (nd2 (lf 1 2682204 16 25 true) (lf 1 2683638 16 27 false))))
      (nd4
        (nd4
          (nd2 (lf 1 2684641 16 29 true) (lf 1 2685481 16 29 false))
          (nd2 (lf 1 2686505 16 27 true) (lf 1 2687488 16 29 false))
          (nd2 (lf 1 2688635 16 27 true) (lf 2 2689618 16 32 false))
          (nd2 (lf 1 2690601 16 27 true) (lf 1 2691871 16 25 false)))
        (nd4
          (nd2 (lf 1 2692915 16 31 true) (lf 1 2694103 16 25 false))
          (nd2 (lf 1 2695393 16 33 true) (lf 1 2696212 16 29 false))
          (nd2 (lf 2 2697032 16 42 true) (lf 1 2697953 16 27 false))
          (nd2 (lf 1 2699121 16 27 true) (lf 1 2700288 16 27 false)))
        (nd4
          (nd2 (lf 1 2701558 16 25 true) (lf 1 2702807 16 27 false))
          (nd2 (lf 1 2703626 16 33 true) (lf 1 2704589 16 27 false))
          (nd2 (lf 1 2705695 16 27 true) (lf 1 2706780 16 27 false))
          (nd2 (lf 1 2707845 16 29 true) (lf 1 2708644 16 31 false)))
        (nd4
          (nd2 (lf 1 2709688 16 27 true) (lf 1 2711101 16 25 false))
          (nd2 (lf 1 2712474 16 29 true) (lf 1 2713293 16 29 false))
          (nd2 (lf 1 2714255 16 27 true) (lf 1 2715300 16 29 false))
          (nd2 (lf 1 2716140 16 31 true) (lf 1 2717123 16 27 false))))
      (nd4
        (nd4
          (nd2 (lf 1 2718433 16 25 true) (lf 1 2719662 16 29 false))
          (nd2 (lf 1 2720666 16 27 true) (lf 1 2721731 16 27 false))
          (nd2 (lf 1 2722816 16 27 true) (lf 1 2723942 16 27 false))
          (nd2 (lf 1 2724925 16 29 true) (lf 1 2725786 16 31 false)))
        (nd4
          (nd2 (lf 1 2726769 16 27 true) (lf 1 2727793 16 27 false))
          (nd2 (lf 1 2729103 16 25 true) (lf 1 2730455 16 27 false))
          (nd2 (lf 1 2731520 16 27 true) (lf 2 2732503 16 32 false))
          (nd2 (lf 1 2733056 16 31 true) (lf 1 2734305 16 25 false)))
        (nd4
          (nd2 (lf 1 2735534 16 27 true) (lf 1 2736415 16 29 false))
          (nd2 (lf 1 2737480 16 27 true) (lf 1 2738729 16 25 false))
          (nd2 (lf 1 2739876 16 27 true) (lf 1 2740900 16 27 false))
          (nd2 (lf 1 2742067 16 27 true) (lf 1 2743071 16 33 false)))
        (nd4
          (nd2 (lf 1 2743869 16 29 true) (lf 1 2744812 16 29 false))
          (nd2 (lf 1 2745774 16 27 true) (lf 1 2747208 16 25 false))
          (nd2 (lf 1 2748580 16 29 true) (lf 1 2749399 16 29 false))
          (nd2 (lf 1 2750403 16 27 true) (lf 1 2751468 16 29 false))))
      (nd4
        (nd4
          (nd2 (lf 1 2752451 16 29 true) (lf 1 2753454 16 27 false))
          (nd2 (lf 1 2754580 16 27 true) (lf 1 2755564 16 29 false))
          (nd2 (lf 1 2756526 16 27 true) (lf 1 2757857 16 25 false))
          (nd2 (lf 1 2759209 16 27 true) (lf 1 2760151 16 31 false)))
        (nd4
          (nd2 (lf 1 2760970 16 29 true) (lf 1 2761994 16 29 false))
          (nd2 (lf 1 2762834 16 31 true) (lf 1 2764001 16 25 false))
          (nd2 (lf 1 2765148 16 27 true) (lf 1 2766377 16 25 false))
          (nd2 (lf 1 2767626 16 29 true) (lf 1 2768466 16 29 false)))
        (nd4
          (nd2 (lf 1 2769408 16 27 true) (lf 1 2770616 16 27 false))
          (nd2 (lf 1 2771763 16 31 true) (lf 1 2772582 16 29 false))
          (nd2 (lf 1 2773320 16 33 true) (lf 1 2774610 16 25 false))
          (nd2 (lf 1 2775941 16 27 true) (lf 1 2777129 16 27 false)))
        (nd4
          (nd2 (lf 1 2778235 16 29 true) (lf 1 2779075 16 29 false))
          (nd2 (lf 1 2780017 16 29 true) (lf 1 2780897 16 29 false))
          (nd2 (lf 1 2782085 16 27 true) (lf 1 2783212 16 29 false))
          (nd2 (lf 1 2784297 16 27 true) (lf 1 2785403 16 29 false)))))
    (nd2
      (nd4
        (nd4
          (nd2 (lf 1 2786468 16 27 true) (lf 1 2787697 16 27 false))
          (nd2 (lf 1 2788762 16 31 true) (lf 1 2789560 16 29 false))
          (nd2 (lf 1 2790605 16 27 true) (lf 1 2791608 16 31 false))
          (nd2 (lf 1 2792387 16 29 true) (lf 1 2793841 16 25 false)))
        (nd4
          (nd2 (lf 1 2795315 16 27 true) (lf 2 2796175 16 33 false))
          (nd2 (lf 1 2797015 16 29 true) (lf 1 2798019 16 29 false))
          (nd2 (lf 1 2799124 16 27 true) (lf 1 2800189 16 29 false))
          (nd2 (lf 1 2801152 16 27 true) (lf 1 2802176 16 27 false)))
        (nd4
          (nd2 (lf 1 2803323 16 27 true) (lf 1 2804572 16 27 false))
          (nd2 (lf 1 2805658 16 29 true) (lf 1 2806764 16 27 false))
          (nd2 (lf 1 2807869 14 39 true) (lf 1 2808484 16 31 false))
          (nd2 (lf 1 2809405 16 29 true) (lf 1 2810593 16 27 false)))
        (nd4
          (nd2 (lf 1 2811884 16 25 true) (lf 1 2813030 16 27 false))
          (nd2 (lf 1 2814116 16 27 true) (lf 1 2815222 16 29 false))
          (nd2 (lf 1 2816000 16 31 true) (lf 1 2817126 16 27 false))
          (nd2 (lf 1 2818294 16 29 true) (lf 1 2819174 16 29 false))))
      (nd3
        (nd4
          (nd2 (lf 1 2820116 16 29 true) (lf 1 2821120 16 27 false))
          (nd2 (lf 1 2822492 16 25 true) (lf 1 2823885 16 29 false))
          (nd2 (lf 1 2824765 16 32 true) (lf 1 2825626 16 30 false))
          (nd2 (lf 1 2826547 16 30 true) (lf 1 2827633 16 28 false)))
        (nd4
          (nd2 (lf 1 2828554 16 32 true) (lf 1 2829681 16 26 false))
          (nd2 (lf 1 2831012 16 26 true) (lf 1 2832138 16 30 false))
          (nd2 (lf 1 2832937 16 30 true) (lf 1 2834145 16 26 false))
          (nd2 (lf 1 2835354 16 32 true) (lf 1 2836193 16 28 false)))
        (nd4
          (nd2 (lf 1 2837156 16 30 true) (lf 1 2838016 16 28 false))
          (nd2 (lf 1 2839081 16 26 true) (lf 1 2840412 16 26 false))
          (nd2 (lf 1 2841723 16 28 true) (lf 1 2842767 16 28 false))
          (nd2 (lf 1 2843689 16 30 true) (lf 1 2844570 16 30 false)))))

private theorem certTree2c_ok :
    checkCertTree certTree2c = some (2650112, true, 2844570, false, 183) := by
  decide

private def certTree2d : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 2845450 16 30 true) (lf 1 2846679 16 26 false))
          (nd2 (lf 1 2847887 16 28 true) (lf 1 2848604 16 34 false))
          (nd2 (lf 1 2849853 16 26 true) (lf 1 2851123 16 28 false))
          (nd2 (lf 1 2852168 16 28 true) (lf 1 2853233 16 30 false)))
        (nd4
          (nd2 (lf 1 2854195 16 28 true) (lf 1 2855240 16 30 false))
          (nd2 (lf 1 2855936 16 34 true) (lf 1 2856960 16 28 false))
          (nd2 (lf 1 2858312 16 26 true) (lf 1 2859643 16 26 false))
          (nd2 (lf 1 2860749 16 28 true) (lf 1 2861527 16 34 false)))
        (nd4
          (nd2 (lf 1 2862510 16 28 true) (lf 1 2863677 16 28 false))
          (nd2 (lf 1 2864701 16 30 true) (lf 1 2865582 16 30 false))
          (nd2 (lf 1 2866647 16 28 true) (lf 1 2867732 16 28 false))
          (nd2 (lf 1 2868859 16 26 true) (lf 1 2870170 16 26 false)))
        (nd4
          (nd2 (lf 1 2871398 16 32 true) (lf 1 2872136 16 30 false))
          (nd2 (lf 1 2872975 16 30 true) (lf 1 2873979 16 28 false))
          (nd2 (lf 1 2875064 16 28 true) (lf 1 2876170 16 26 false))
          (nd2 (lf 1 2877399 16 26 true) (lf 1 2878546 16 28 false))))
      (nd4
        (nd4
          (nd2 (lf 1 2879570 16 28 true) (lf 1 2880553 16 34 false))
          (nd2 (lf 1 2881536 16 28 true) (lf 1 2882724 16 28 false))
          (nd2 (lf 1 2883666 16 32 true) (lf 1 2884547 16 28 false))
          (nd2 (lf 1 2885345 16 30 true) (lf 1 2886820 16 24 false)))
        (nd4
          (nd2 (lf 2 2888274 16 44 true) (lf 1 2889052 16 28 false))
          (nd2 (lf 1 2890117 16 28 true) (lf 1 2891100 16 30 false))
          (nd2 (lf 1 2891858 16 34 true) (lf 1 2892984 16 26 false))
          (nd2 (lf 1 2894131 16 28 true) (lf 1 2895237 16 26 false)))
        (nd4
          (nd2 (lf 1 2896323 16 28 true) (lf 1 2897388 16 28 false))
          (nd2 (lf 1 2898534 16 28 true) (lf 1 2899661 16 28 false))
          (nd2 (lf 1 2900726 16 32 true) (lf 1 2901422 16 32 false))
          (nd2 (lf 1 2902426 16 28 true) (lf 1 2903450 16 28 false)))
        (nd4
          (nd2 (lf 1 2904556 16 26 true) (lf 1 2905907 16 26 false))
          (nd2 (lf 1 2907238 16 30 true) (lf 1 2908037 16 30 false))
          (nd2 (lf 1 2908795 16 32 true) (lf 1 2909901 16 28 false))
          (nd2 (lf 1 2911089 16 28 true) (lf 1 2912072 16 30 false))))
      (nd4
        (nd4
          (nd2 (lf 1 2912932 16 30 true) (lf 1 2914058 16 26 false))
          (nd2 (lf 1 2915287 16 26 true) (lf 1 2916454 16 28 false))
          (nd2 (lf 1 2917601 16 28 true) (lf 1 2918523 16 30 false))
          (nd2 (lf 1 2919485 16 28 true) (lf 1 2920428 16 32 false)))
        (nd4
          (nd2 (lf 1 2921124 16 30 true) (lf 1 2922476 16 26 false))
          (nd2 (lf 1 2923827 16 28 true) (lf 1 2924851 16 28 false))
          (nd2 (lf 1 2925855 16 28 true) (lf 1 2926879 16 28 false))
          (nd2 (lf 1 2927944 16 28 true) (lf 1 2928865 16 30 false)))
        (nd4
          (nd2 (lf 1 2929971 16 28 true) (lf 1 2930995 16 34 false))
          (nd2 (lf 1 2931732 16 30 true) (lf 1 2932982 16 26 false))
          (nd2 (lf 1 2934354 16 26 true) (lf 1 2935583 16 30 false))
          (nd2 (lf 1 2936463 16 30 true) (lf 1 2937283 16 34 false)))
        (nd4
          (nd2 (lf 1 2938204 16 28 true) (lf 1 2939290 16 28 false))
          (nd2 (lf 1 2940396 16 28 true) (lf 1 2941399 16 28 false))
          (nd2 (lf 1 2942628 16 26 true) (lf 1 2943877 16 30 false))
          (nd2 (lf 1 2944614 16 30 true) (lf 1 2945782 16 26 false))))
      (nd4
        (nd4
          (nd2 (lf 1 2947031 16 30 true) (lf 1 2947912 16 32 false))
          (nd2 (lf 1 2948649 16 30 true) (lf 1 2949632 16 28 false))
          (nd2 (lf 1 2950779 16 26 true) (lf 1 2952131 16 26 false))
          (nd2 (lf 1 2953400 16 34 true) (lf 1 2954281 16 28 false)))
        (nd4
          (nd2 (lf 1 2955305 16 32 true) (lf 1 2956104 16 30 false))
          (nd2 (lf 1 2957148 16 28 true) (lf 1 2958254 16 28 false))
          (nd2 (lf 1 2959360 16 28 true) (lf 1 2960343 16 30 false))
          (nd2 (lf 1 2961347 16 28 true) (lf 1 2962657 16 26 false)))
        (nd4
          (nd2 (lf 1 2963907 16 32 true) (lf 1 2964705 16 30 false))
          (nd2 (lf 1 2965709 16 28 true) (lf 1 2966651 16 32 false))
          (nd2 (lf 1 2967572 16 28 true) (lf 1 2968474 16 30 false))
          (nd2 (lf 1 2969846 16 26 true) (lf 1 2971238 16 30 false)))
        (nd4
          (nd2 (lf 1 2972119 16 30 true) (lf 1 2973082 16 28 false))
          (nd2 (lf 1 2974003 16 30 true) (lf 1 2975109 16 28 false))
          (nd2 (lf 1 2976276 16 30 true) (lf 1 2977055 16 30 false))
          (nd2 (lf 1 2977997 16 28 true) (lf 1 2979205 16 26 false)))))
    (nd2
      (nd4
        (nd4
          (nd2 (lf 1 2980413 16 28 true) (lf 1 2981581 16 28 false))
          (nd2 (lf 1 2982728 16 28 true) (lf 1 2983690 16 34 false))
          (nd2 (lf 1 2984407 16 32 true) (lf 1 2985288 16 30 false))
          (nd2 (lf 1 2986516 16 26 true) (lf 1 2987643 16 30 false)))
        (nd4
          (nd2 (lf 1 2988728 16 28 true) (lf 1 2989957 16 28 false))
          (nd2 (lf 1 2990940 16 32 true) (lf 1 2991903 16 28 false))
          (nd2 (lf 1 2993029 16 28 true) (lf 1 2994012 16 30 false))
          (nd2 (lf 1 2994995 16 30 true) (lf 1 2995958 16 30 false)))
        (nd4
          (nd2 (lf 1 2996716 16 34 true) (lf 1 2998108 16 26 false))
          (nd2 (lf 1 2999542 16 28 true) (lf 1 3000627 16 32 false))
          (nd2 (lf 1 3001242 16 38 true) (lf 1 3002327 16 28 false))
          (nd2 (lf 1 3003372 16 34 true) (lf 1 3004232 16 28 false)))
        (nd4
          (nd2 (lf 1 3005379 16 28 true) (lf 1 3006505 16 28 false))
          (nd2 (lf 1 3007611 16 28 true) (lf 1 3008655 16 28 false))
          (nd2 (lf 1 3009761 16 28 true) (lf 1 3010970 16 28 false))
          (nd2 (lf 2 3011907 16 45 true) (lf 1 3012751 16 30 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3013673 16 32 true) (lf 1 3014574 16 28 false))
          (nd2 (lf 1 3015864 16 26 true) (lf 1 3017134 16 28 false))
          (nd2 (lf 1 3018281 16 28 true) (lf 1 3019366 16 32 false))
          (nd2 (lf 1 3020145 16 30 true) (lf 1 3021005 16 30 false)))
        (nd4
          (nd2 (lf 1 3022213 16 28 true) (lf 1 3023401 16 32 false))
          (nd2 (lf 1 3024118 16 30 true) (lf 1 3025142 16 28 false))
          (nd2 (lf 1 3026412 16 26 true) (lf 1 3027661 16 28 false))
          (nd2 (lf 1 3028705 16 28 true) (lf 1 3029729 16 30 false)))
        (nd4
          (nd2 (lf 1 3030651 16 30 true) (lf 1 3031491 16 30 false))
          (nd2 (lf 1 3032453 16 30 true) (lf 1 3033477 16 28 false))
          (nd2 (lf 1 3034808 16 26 true) (lf 1 3036119 16 30 false))
          (nd2 (lf 1 3036918 16 30 true) (lf 1 3037901 16 28 false)))
        (lf 1 3039048 16 28 true)))

private theorem certTree2d_ok :
    checkCertTree certTree2d = some (2845450, true, 3039048, true, 184) := by
  decide

/-- Block 2 yields 737 distinct critical-line zeros of `hardyZ` strictly inside
`(2250711 / 1024, 3039048 / 1024)`. -/
theorem zetaCert2_zeros :
    2250711 ≤ 3039048 ∧
      (if false then 0 < hardyZ (((2250711 : ℕ) : ℝ) / 1024)
        else hardyZ (((2250711 : ℕ) : ℝ) / 1024) < 0) ∧
      (if true then 0 < hardyZ (((3039048 : ℕ) : ℝ) / 1024)
        else hardyZ (((3039048 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 737 ∧
        ∀ t ∈ Z, ((2250711 : ℕ) : ℝ) / 1024 < t ∧
          t < ((3039048 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree2a certTree2a_ok
  have hb := certTree_zeros certTree2b certTree2b_ok
  have hc := certTree_zeros certTree2c certTree2c_ok
  have hd := certTree_zeros certTree2d certTree2d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
