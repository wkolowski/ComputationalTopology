# Obliczeniowa topologia

Pracujemy w systemie z uniwersum irrelewantnych klasycznych zdań, w którym można dowodzić terminację po fakcie.

Zaczynamy od dania sobie monady `Partial`, która będzie reprezentowała potencjalną nieterminację. Elementy `Partial A` to `pure a` (terminujący) i `bot` (nieterminujący).

Możemy teraz zdefiniować sobie `Sierpiński := Partial Unit`, czyli jest dokładnie jeden element terminujący i jeden nieterminujący, łącznie dwa. Pachnie jak `Bool`, ale to co innego, bo są tylko trzy funkcje `Sierpiński -> Sierpiński`: identyczność, stale `pure tt`, stale `bot`. Nie da rady zrobić negacji, bo nie da rady sprawdzić, czy program sterminował, a potem go flipnąć.

Musimy mieć jeszcze prymityw `race` do zapuszczania współbieżnego, którego równania działają w przybliżeniu tak:

```
race : Sierpiński -> Sierpiński -> Sierpiński
race (pure tt) _ = pure tt
race _ (pure tt) = pure tt
race _ _         = bot
```

Dzięki niemu możemy zapuścić przeliczalnie wiele programów na raz:

```
dovetail : (Nat -> Sierpiński) -> Sierpiński
dovetail f = race (f 0) (dovetail (fun n => f (1 + n)))
```

Zauważmy, że tak jak `A -> Prop` to typ predykatów, a `A -> Bool` to typ rozstrzygalnych predykatów, tak `A -> Sierpiński` to typ semirozstrzygalnych predykatów, tzn. takich, które terminują gdy prawda i nieterminują, gdy nieprawda.

Mając przestrzeń `Sierpiński`ego, możemy robić topologię. Kluczowy skok pojęciowy: `Open A := A -> Sierpiński`, tzn. zbiory otwarte w przestrzeni `A` to to samo, co semirozstrzygalne predykaty na `A`. Innymi słowy, zbiór jest otwarty jeżeli potwierdzenie należenia do niego wymaga jedynie skończonej ilości informacji (bo tylko tyle można przeanalizować, gdy funkcja terminuje). Dualnie, zbiór jest domknięty, gdy zaprzeczenie należenia do niego wymaga jedynie skończonej ilości informacji.

Najpierw zauważmy, że `Open A` ma odpowiednią strukturę:
- Jest należenie: `x ∈ u := u x = pure tt`
- Jest góra: `fun _ => pure tt`
- Jest dół: `fun _ => bot`
- Jest przekrój: `u ∩ v := fun x => bind (u x) (fun _ => v x)`
- Jest suma `u ∪ v := fun x => race (u x) (v x)`
- I są sumy: `⋃ v := dovetail v`

Różnica między obliczeniową i klasyczną topologią jest taka, że w klasyczna topologia jest zamknięta na skończone przekroje i dowolne sumy, a obliczeniowa na skończone przekroje i *semirozstrzygalne* sumy.

Analizując zachowanie semirozstrzygalnych obserwacji dla danego typu będziemy w stanie odzyskać całą klasyczną topologię bez uczenia się dziwnych rzeczy na pamięć. Żeby poznać topologię konkretnego typu, wystarczy znaleźć podbazę, a potem domknąć ją na sumy i przekroje:
- *Podbaza* to najbardziej podstawowe obserwacje (czyli zbiory otwarte), jakie możemy wykonać na elementach danego typu.
- *Baza* to wszystkie przekroje obserwacji należących do podbazy
- Dowolne zbiory otwarte to semirozstrzygalne sumy obserwacji bazowych

Dla liczb naturalnych:
- Podbaza: porównanie z konkretną liczbą
- Baza: nic ciekawego, liczba nie może być równa dwóm różnym liczbom
- Zbiory otwarte: semirozstrzygalne sumy porównań z konkretną liczba, czyli w zasadzie należenie do dowolnego zbioru liczb
- Konkluzja: każdy zbiór liczb naturalnych jest otwarty, a zatem jest to przestrzeń dyskretna

Dla liczb konaturalnych:
- Podbaza: równość z liczbą naturalną, bycie większym od liczby naturalnej
- Baza: nic ciekawego, wciąż równość lub bycie większym od liczby naturalnej
- Zbiory otwarte: z semirozstrzygalnych sum wychodzą zbiory postaci "jakieś liczby naturalne, a potem wszystkie większe niż N"
- Konkluzja: jak widać, tutaj topologia już nie jest dyskretna, a nieskończona liczba omega nie jest otwarta (nie można jej zaobserwować w izolacji od innych liczb), za to jest domknięta (bo jest dopełnienie to wszystkie liczby naturalne, czyli semirozstrzygalna suma porównań z pojedynczą liczbą naturalną)

Dla funkcji `Nat -> Nat`:
- Podbaza: `f n = k` – porówanie wyniku na konkretnym argumencie
- Baza: `f n1 = k1 /\ f n2 = k2 /\ ... /\ f n_i = k_i` – porównanie wyników na skończenie wielu argumentach, czyli w skrócie coś w stylu "czy prefiksem tej funkcji jest pewna skończona funkcja częściowa"
- Zbiory otwarte: semirozstrzygalne sumy dają coś w stylu "czy prefiksem tej funkcji jest jedna z przeliczalnie wielu skończonych funkcji częściowych"
- Konkluzja: wszystkie zbiory otwarte są nieskończone, ale niektóre domknięte są skończone (bo nierówność z konkretną funkcją można semirozstrzygnąć w skończonym czasie)

Póki co wszystko wygląda bardzo "klasycznie", ale są też ciekawostki. Po pierwsze, liczby wymierne mają jedyną słuszną topologię, czyli topologię dyskretną, bo można rozstrzygać ich równość.

Ale jeśli rozważymy typ `{ r : Real | exists q : Rational, r = q }`, czyli podprzestrzeń liczb rzeczywistych, które akurat jakiś dziwnym trafem przez przypadek są równe jakiejś liczbie wymiernej, to okazuje się, że typ ten dziedziczy topologię euklidesową i nie jest nijak izomorficzny ze zwykłymi liczbami wymiernymi — nie da się odzyskać liczby wymiernej z liczby rzeczywistej, jeśli jedynie wiemy, że liczba rzeczywista zbiega do tej liczby wymiernej.

Jeśli umiemy rozszyfrować topologię podstawowych przestrzeni, dalej jest już w miarę łatwo — topologię różnych konstrukcji można stosunkowo łatwo z nich wyczytać:
- Obserwacje `A + B` to pary obserwacji `A` i `B`, bo `A + B -> Sierpiński = (A -> Sierpiński) * (B -> Sierpiński)`
- Obserwacje `A * B` to obserwacje `A` i `B` na raz (typ `A * B -> Sierpiński = A -> B -> Sierpiński`)
- Obserwacje `A -> B` są trochę cięższe do opisania, ale sprowadzają się do tego, że podbaza to obserwacje `B` dla konkretnego wejścia, a reszta jest generowana przez przekroje i semirozstrzygalne sumy
- Obserwacje `{ x : A | P x }` to obserwacje `A` zawężone do elementów spełniających `P`
- Obserwacje ilorazu `A / R` to te obserwacje `A`, które respektują relację `R`

W obliczeniowej topologii można se też łatwo podefiniować różne klasyczne rodzaje przestrzeni. Przestrzeń jest:
- dyskretna gdy ma rozstrzygalną równość
- spójna gdy wszystkie funkcje w `Bool` są stałe
- niedyskretna gdy wszystkie funkcje w `Sierpiński` są stałe
- totally separated (?) gdy punkty nierozróżnialne przez predykaty rozstrzygalne / zbiory domknięto-otwarte (`A -> Bool`) są równe
- T0 gdy punkty nierozróżnialne przez predykaty semirozstrzygalne / zbiory otwarte (`A -> Sierpiński`) są równe
- Hausdorffa gdy różność (`x <> y`) jest semirozstrzygalna/otwarta (uwaga: jeśli istnieją dziwne typy, to ta definicja działa tylko dla homotopicznych zbiorów)
- zwarta gdy kwantyfikator uniwersalny jest semirozstrzygalny
- overt (?) gdy kwantyfikator egzystencjalny jest semirozstrzygalny

Ah, no i jeszcze jedno: pewnie zauważyliście, że nie padło ani słowo o funkcjach ciągłych, bo rzecz jasna wszystkie funkcje są ciągłe. Jesli mamy `f : A -> B` i zbiór otwarty `u : B -> Sierpiński`, to przeciwobraz `fun x => u (f x)` jest oczywiście typu `A -> Sierpiński`, czyli z definicji jest zbiorem otwartym.

I tak się żyje na tej wsi. Nigdy więcej zapamiętywania pierdół! Wystarczy porozmyślać se, co też da się semirozstrzygnąć, i voilà, znamy topologię

Oczywiście nie jest idealnie i to nie jest dokładnie to samo, co klasyczna topologia. W klasycznej topologii możemy se robić jakieś zjebane przestrzanie po prostu je definiując. W obliczeniowej topologii jeśli chcemy dostać zjebaną przestrzeń, to najpierw musimy wymyślić, jak ją zdefiniować za pomocą tego, co już mamy, np. może być ciężko zrobić nieprzeliczalną przestrzeń dyskretną. Nie jest też tak, że za darmo dostajemy wszystkie twierdzenia, np. zwartość przestrzeni Cantora (`Nat -> Bool`) nie przechodzi, bo nie mamy niczego co dałoby nam jej moduł ciągłości, tak samo jak i w zwykłej teorii typów.

Polecam trochę postudiować topologię w takim wydaniu, bardzo przyjemna – ja poświęciłem prawie 24 godziny zegarowe na dyskusje o tym z GPT, podejrzewam że już tego wszystkiego nie zapomnę.

Oczywiście nie jest tak, że wymyśliłem to wszystko sam — jest gdzieś książka, która opowiada o topologii mniej więcej w takim wydaniu w Haskellu, kiedyś nawet ją przeglądałem, ale średnio zapadła mi w pamięć, bo nie dawała aż tak jasnej analogii z klasyczną topologią. Czytałem też z dekadę temu książkę o bezpunktowej topologii, która pewnie próbowała przekazać coś takiego jak tu rozpisałem, ale była chujowo napisana (albo chuja z niej zrozumiałem). No i jest jeszcze typowa topologia Martina Escardó...
