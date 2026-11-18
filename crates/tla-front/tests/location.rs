//! Port of `test/tla2sany/st/LocationTest.java` (`tla_front::location`).

use std::collections::BTreeSet;
use tla_front::location::Location;

/// Java: `tla2sany.st.LocationTest#testContains`
#[test]
fn test_contains() {
    assert!(Location::new(0, 0, 10, 10).includes(&Location::new(0, 0, 10, 10)));
    assert!(!Location::new(1, 0, 10, 9).includes(&Location::new(0, 0, 10, 10)));

    assert!(Location::new(0, 0, 10, 10).includes(&Location::new(1, 0, 10, 9)));
    assert!(!Location::new(1, 0, 10, 9).includes(&Location::new(0, 0, 10, 10)));

    let parsed_locations = Location::get_parsed_locations(
        "line 781, col 31 to line 784, col 68 of module OpenAddressing\n\
         line 783, col 38 to line 784, col 68 of module OpenAddressing\n\
         line 784, col 41 to line 784, col 68 of module OpenAddressing\n\
         line 786, col 30 to line 786, col 69 of module OpenAddressing\n\
         line 793, col 29 to line 793, col 63 of module OpenAddressing",
    );

    assert!(parsed_locations[0].includes(&parsed_locations[0]));

    assert!(parsed_locations[0].includes(&parsed_locations[1]));
    assert!(!parsed_locations[1].includes(&parsed_locations[0]));

    assert!(parsed_locations[0].includes(&parsed_locations[2]));
    assert!(!parsed_locations[2].includes(&parsed_locations[0]));

    assert!(!parsed_locations[0].includes(&parsed_locations[3]));
    assert!(!parsed_locations[3].includes(&parsed_locations[0]));
    assert!(!parsed_locations[4].includes(&parsed_locations[0]));
}

/// Java: `tla2sany.st.LocationTest#testContains2`
#[test]
fn test_contains2() {
    let outer =
        Location::parse_location("line 109, col 1 to line 120, col 19 of module EWD998Chan");
    let inner =
        Location::parse_location("line 119, col 24 to line 119, col 28 of module EWD998Chan");
    assert!(!inner.includes(&outer));
    assert!(outer.includes(&inner));

    let outer = Location::parse_location("line 6, col 1 to line 6, col 16 of module Debug02");
    let inner = Location::parse_location("line 6, col 9 to line 6, col 9 of module Debug02");
    assert!(!inner.includes(&outer));
    assert!(outer.includes(&inner));
}

/// Java: `tla2sany.st.LocationTest#testComparator`
#[test]
fn test_comparator() {
    let parsed_locations = Location::get_parsed_locations(
        "line 15, col 9 to line 15, col 9 of module CostMetrics\n\
         line 15, col 9 to line 15, col 17 of module CostMetrics\n\
         line 8, col 11 to line 8, col 11 of module CostMetrics\n\
         line 8, col 13 to line 8, col 13 of module CostMetrics\n\
         line 8, col 9 to line 8, col 15 of module CostMetrics\n\
         line 14, col 15 to line 14, col 17 of module CostMetrics\n\
         line 15, col 15 to line 15, col 17 of module CostMetrics\n\
         line 16, col 34 to line 16, col 52 of module CostMetrics\n\
         line 8, col 9 to line 8, col 15 of module CostMetrics\n\
         line 16, col 42 to line 16, col 51 of module CostMetrics\n\
         line 16, col 42 to line 16, col 50 of module CostMetrics\n\
         line 16, col 46 to line 16, col 46 of module CostMetrics\n\
         line 16, col 46 to line 16, col 50 of module CostMetrics\n\
         line 16, col 46 to line 16, col 50 of module CostMetrics\n\
         line 23, col 6 to line 25, col 18 of module CostMetrics\n\
         line 18, col 9 to line 18, col 9 of module CostMetrics",
    );
    assert_eq!(16, parsed_locations.len());

    // TreeSet<Location>
    let locations: BTreeSet<Location> = parsed_locations.into_iter().collect();
    assert_eq!(14, locations.len());

    let mut iterator = locations.iter();
    let mut l = iterator.next().unwrap();
    for _ in 1..locations.len() {
        let next = iterator.next().unwrap();
        assert!(l.b_line <= next.b_line);
        if l.b_line == next.b_line {
            assert!(l.b_column <= next.b_column);
            if l.b_column == next.b_column {
                assert!(l.e_line <= next.e_line);
                if l.e_line == next.e_line {
                    assert!(l.e_column < next.e_column);
                }
            }
        }
        l = next;
    }
}
